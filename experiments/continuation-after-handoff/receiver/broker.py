"""AI-written. Run a private Unix-socket Redis and read its text-only RESP2 replies."""

from contextlib import contextmanager
from pathlib import Path
import shutil
import socket
import subprocess
from tempfile import TemporaryDirectory
import time


class Client:
    """One connection to the experiment's private Redis socket."""

    def __init__(self, path):
        self.path = path

    def __enter__(self):
        self.socket = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            self.socket.settimeout(10)
            self.socket.connect(self.path)
            self.reader = self.socket.makefile("rb")
        except BaseException:
            self.socket.close()
            raise
        return self

    def __exit__(self, *exc):
        try:
            self.reader.close()
        finally:
            self.socket.close()

    def cmd(self, *args):
        if not args:
            raise ValueError("empty Redis command")
        parts = [f"*{len(args)}\r\n".encode("ascii")]
        for arg in args:
            data = str(arg).encode("utf-8")
            parts.extend((f"${len(data)}\r\n".encode("ascii"), data, b"\r\n"))
        self.socket.sendall(b"".join(parts))
        return self._reply()

    def _reply(self):
        line = self.reader.readline()
        if not line.endswith(b"\r\n"):
            raise ConnectionError("truncated RESP2 header")
        kind, value = line[:1], line[1:-2]
        if kind == b"+":
            return value.decode("utf-8")
        if kind == b"-":
            raise RuntimeError(f"Redis rejected command: {value.decode('utf-8')}")
        if kind == b":":
            return int(value)
        if kind not in (b"$", b"*"):
            raise ValueError(f"unknown RESP2 header {kind!r}")
        length = int(value)
        if length == -1:
            return None
        if length < 0:
            raise ValueError(f"invalid RESP2 length {length}")
        if kind == b"*":
            return [self._reply() for _ in range(length)]
        data = self.reader.read(length)
        if len(data) != length or self.reader.read(2) != b"\r\n":
            raise ConnectionError("truncated RESP2 bulk string")
        return data.decode("utf-8")


def send(client, stream, **fields):
    """Append named fields and return the Redis-generated stream entry ID."""
    if not fields:
        raise ValueError("a stream event needs at least one field")
    args = []
    for name, value in fields.items():
        args.extend((name, str(value)))
    return client.cmd("XADD", stream, "*", *args)


def events(client, stream):
    """Return the original fields for each stream entry in server order."""
    result = []
    for _, flat in client.cmd("XRANGE", stream, "-", "+"):
        row = dict(zip(flat[::2], flat[1::2], strict=True))
        if len(row) * 2 != len(flat):
            raise ValueError(f"duplicate fields in stream {stream}")
        result.append(row)
    return result


@contextmanager
def server():
    """Own a temporary Redis process with no TCP listener or on-disk database."""
    binary = shutil.which("redis-server")
    if binary is None:
        raise RuntimeError("this experiment requires redis-server on PATH")
    # Keep the socket path short enough for sockaddr_un even on macOS.
    with TemporaryDirectory(prefix="sg3-", dir="/tmp") as directory:
        path = str(Path(directory) / "redis.sock")
        log_path = Path(directory) / "redis.log"
        args = [binary, "--port", "0", "--unixsocket", path, "--unixsocketperm", "700",
                "--save", "", "--appendonly", "no", "--daemonize", "no", "--dir", directory]
        with log_path.open("wb") as log:
            process = subprocess.Popen(args, cwd=directory, stdin=subprocess.DEVNULL,
                                       stdout=log, stderr=subprocess.STDOUT)
        ready = False
        try:
            deadline = time.monotonic() + 10
            while time.monotonic() < deadline and process.poll() is None:
                try:
                    with Client(path) as client:
                        ready = client.cmd("PING") == "PONG"
                except (FileNotFoundError, ConnectionRefusedError):
                    pass
                if ready:
                    break
                time.sleep(0.01)
            if not ready:
                raise RuntimeError(f"private Redis failed to start: {log_path.read_text()[-1500:]}")
            yield path
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    code = process.wait(timeout=6)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
                    raise RuntimeError("private Redis did not stop after SIGTERM")
                if ready and code != 0:
                    raise RuntimeError(f"private Redis stopped with exit code {code}")
            elif ready:
                raise RuntimeError(f"private Redis exited unexpectedly: {log_path.read_text()[-1500:]}")
