"""Read shell command text and say what it would visibly do.

`read_command(text)` splits the text the way a POSIX shell would (quotes,
operators, newlines, comments, here-documents, `$(...)`, backticks), looks
through wrappers (`sudo`, `env`, `xargs`, `find -exec`, `sh -c`, `eval` ...) and
decides on program, subcommand and flags. It never runs anything.

What this is not: a complete list, or a sandbox. Aliases, functions, scripts,
makefiles, hooks and programs it has never heard of can do anything. So the
three lists point in the safe direction: text that cannot be parsed, or whose
program is not on a list, is reported as `unknown`, never as harmless. A script
named on the command line (`python3 a.py`, `bash a.sh`, `make test`) is counted
as ordinary although its contents are not read.

`shlex` alone is not used because it cannot tell a quoted `";"` from an operator
and does not see `$(...)`. Pure Python 3.11+ standard library.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import posixpath
import re

MAX_CHARS = 20000
MAX_DEPTH = 6

SHELLS = frozenset("sh bash zsh dash ksh fish ash".split())
# Wrappers that run the rest of the line -> their one-letter options that take a value.
_WRAPPERS = {
    "sudo": "ughpCTUDRr", "doas": "uC", "env": "uCP", "command": "", "builtin": "", "exec": "a", "nohup": "", "time": "fo",
    "nice": "n", "timeout": "sk", "gtimeout": "sk", "stdbuf": "ioe", "caffeinate": "tw", "setsid": "", "xargs": "adEILnPsJRS",
}
_LONG_WITH_VALUE = frozenset("--user --group --unset --chdir --signal --kill-after --adjustment --max-args --max-procs --delimiter --arg-file".split())
_KEYWORDS = frozenset("if then else elif fi while until do done ! { } esac".split())

# Read, print, or steer the shell itself.
_READERS = frozenset(
    "ls cat head tail less more wc grep egrep fgrep rg ag uniq cut tr diff cmp comm stat file du df ps pgrep uptime which whereis "
    "type echo printf pwd date whoami hostname id uname printenv jq test [ [[ true false : sleep basename dirname realpath readlink "
    "base64 md5 md5sum shasum sha256sum sha1sum cksum tree nl od xxd hexdump strings column seq expr read export set unset local declare "
    "wait jobs exit return break continue shift man lsof vm_stat sw_vers mktemp".split()
)
# Write ordinary local files. What they write is checked against the protected paths.
_WRITERS = frozenset("mkdir touch cp mv ln tee rmdir install".split())
# Build and test tools: regex the first word after the options must match (None: any use is ordinary).
_RUNNERS = {
    "pytest": None, "lean": None, "ruff": None, "mypy": None, "pyright": None, "tsc": None, "eslint": None,
    "cargo": r"check|build|test|clippy|fmt|run|bench|doc|tree|metadata", "lake": r"build|test|lint|env|exe", "lakew": r"build|test|lint|env|exe",
    "make": r"(test|check|build|lint|all|help).*", "go": r"test|build|vet|fmt|list|version|env",
    "npm": r"(test|typecheck|lint|build|check|ls|list).*", "pnpm": r"(test|typecheck|lint|build|check|ls|list).*",
    "yarn": r"(test|typecheck|lint|build|check|list).*",
}
_RUNNER_VALUE_OPTIONS = frozenset("--manifest-path --color --config -d --dir -C --filter -F -w --prefix -j -f".split())
_DESTROYERS = re.compile(r"(shred|srm|wipefs|truncate|mkfs.*|newfs.*|rm_rf|wipe|nuke|destroy)")
_DESTROY_SUBCOMMAND = re.compile(r"(destroy|wipe|nuke|purge|erase\w*)", re.IGNORECASE)
_CODE_DESTROYS = re.compile(
    r"shutil\.rmtree|os\.(remove|unlink|rmdir)|\.unlink\(|rmSync|unlinkSync|rm_rf|rm\s+-\w*[rR]|"
    r"\bdrop\s+(table|database|schema)\b|\bdelete\s+from\b|\btruncate\s+table\b",
    re.IGNORECASE,
)
_SQL_WRITE = re.compile(r"\s*(delete\s+from|drop\s+\w+|truncate\s+\w+|update\s+\S+\s+set|insert\s+into|alter\s+\w+|create\s+\w+)\b", re.IGNORECASE)
_OTHER_PROGRAMS = frozenset(
    "git find xargs sed awk gawk sort yq cd pushd popd rm unlink dd eval trap source curl wget ssh scp rsync chmod chown chflags kill pkill "
    "killall docker kubectl terraform gh brew pip pip3 pipx psql mysql sqlite3 redis-cli tar unzip zip osascript perl ruby php launchctl "
    "crontab diskutil systemctl shutdown reboot python python3 node deno bun uv npx patch parallel fetch mount umount".split()
)
PROGRAMS = SHELLS | _READERS | _WRITERS | _OTHER_PROGRAMS | frozenset(_WRAPPERS) | frozenset(_RUNNERS) | {"shred", "srm", "wipefs", "truncate", "mkfs", "rm_rf"}
# Programs that are also everyday words: prose needs a flag, a path or an operator to count as a command.
_WORDS = frozenset(
    "find test cat time make cut sort read file head tail touch kill install patch more less type command exec date set export local wait "
    "column tree source fetch wipe trap echo true false return exit continue break shift watch man node go split".split()
)

_GIT_READS = frozenset(
    "status log diff show ls-files ls-tree grep blame shortlog describe rev-parse rev-list cat-file merge-base merge-tree for-each-ref "
    "show-ref name-rev diff-tree diff-index diff-files range-diff whatchanged count-objects fsck check-ignore check-attr var version help "
    "add mv commit-tree write-tree hash-object".split()
)


class Unreadable(ValueError):
    """The text is not something this module can split."""


@dataclass
class _Simple:
    words: list[str] = field(default_factory=list)
    redirects: list[str] = field(default_factory=list)  # files written to
    nested: list[str] = field(default_factory=list)  # text of $(...), `...`, <(...)
    stdin: list[str] = field(default_factory=list)  # here-documents and here-strings


@dataclass
class CommandReading:
    destructive: list[str] = field(default_factory=list)
    unknown: list[str] = field(default_factory=list)
    writes: list[tuple[str, bool]] = field(default_factory=list)  # (path, the old name goes away)
    commits: bool = False


# --- splitting -------------------------------------------------------------


def _close(text: str, i: int, opener: str, closer: str) -> int:
    """Index of the `closer` that ends a group whose body starts at `i`."""
    depth, quote = 1, ""
    while i < len(text):
        c = text[i]
        if c == "\\" and quote != "'":
            i += 1
        elif quote:
            quote = "" if c == quote else quote
        elif c in "'\"":
            quote = c
        elif c == opener:
            depth += 1
        elif c == closer:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    raise Unreadable(f"no closing {closer}")


class _Splitter:
    def __init__(self, text: str) -> None:
        self.text, self.i = text, 0
        self.out: list[_Simple] = []
        self.cur = _Simple()
        self.word: list[str] | None = None
        self.quoted = False
        self.redirect = ""
        self.heredocs: list[tuple[_Simple, str, bool]] = []

    def dollar(self) -> str:
        """Consume a `$...` or backtick form at `i`; return what stands for it in the word."""
        t, i = self.text, self.i
        if t[i] == "`":
            j = i + 1
            while j < len(t) and t[j] != "`":
                j += 2 if t[j] == "\\" else 1
            if j >= len(t):
                raise Unreadable("no closing backtick")
            self.cur.nested.append(t[i + 1 : j].replace("\\`", "`"))
            self.i = j + 1
            return "$()"
        nxt = t[i + 1 : i + 2]
        if nxt == "(":
            j = _close(t, i + 2, "(", ")")
            body = t[i + 2 : j]
            if not (body.startswith("(") and body.endswith(")") and ";" not in body):  # else $((arithmetic))
                self.cur.nested.append(body)
            self.i = j + 1
            return "$()"
        if nxt == "{":
            j = _close(t, i + 2, "{", "}")
            self.cur.nested.extend(_substitutions(t[i + 2 : j]))
            self.i = j + 1
            return "${}"
        self.i = i + 1
        return "$"

    def double_quoted(self) -> str:
        t, out = self.text, []
        self.i += 1
        while self.i < len(t):
            c = t[self.i]
            if c == '"':
                self.i += 1
                return "".join(out)
            if c == "\\" and self.i + 1 < len(t):
                esc = t[self.i + 1]
                out.append("" if esc == "\n" else esc if esc in '$`"\\' else c + esc)
                self.i += 2
            elif c in "$`":
                out.append(self.dollar())
            else:
                out.append(c)
                self.i += 1
        raise Unreadable("no closing double quote")

    def end_word(self) -> None:
        if self.word is None:
            return
        w, self.word = "".join(self.word), None
        op, self.redirect = self.redirect, ""
        if not op:
            self.cur.words.append(w)
        elif op in ("<<", "<<-"):
            self.heredocs.append((self.cur, w, self.quoted))
        elif op == "<<<":
            self.cur.stdin.append(w)
        elif ">" in op and not (op.endswith("&") and re.fullmatch(r"\d+-?|-", w)):
            self.cur.redirects.append(w)
        self.quoted = False

    def end_command(self) -> None:
        self.end_word()
        if self.redirect:
            raise Unreadable("redirection without a file")
        self.out.append(self.cur)
        self.cur = _Simple()

    def read_heredocs(self) -> None:
        for owner, end, quoted in self.heredocs:
            lines: list[str] = []
            while True:
                if self.i >= len(self.text):
                    raise Unreadable("here-document does not end")
                stop = self.text.find("\n", self.i)
                stop = len(self.text) if stop < 0 else stop
                line, self.i = self.text[self.i : stop], stop + 1
                if line.strip("\t") == end:
                    break
                lines.append(line)
            owner.stdin.append("\n".join(lines))
            if not quoted:
                owner.nested.extend(_substitutions("\n".join(lines)))
        self.heredocs = []

    def split(self) -> list[_Simple]:
        t = self.text
        while self.i < len(t):
            c = t[self.i]
            in_test = self.cur.words[:1] == ["[["] and "]]" not in self.cur.words
            if c == "\\":
                if self.i + 1 >= len(t):
                    raise Unreadable("ends in a backslash")
                if t[self.i + 1] != "\n":
                    self.word = [*(self.word or ()), t[self.i + 1]]
                self.i += 2
            elif c in "'\"" or t.startswith("$'", self.i):
                self.word, self.quoted = self.word or [], True
                if c == '"':
                    self.word.append(self.double_quoted())
                    continue
                start = self.i + (2 if c == "$" else 1)
                stop = t.find("'", start)
                if stop < 0 or (c == "$" and "\\" in t[start:stop]):
                    raise Unreadable("single quote does not end, or holds escapes")
                self.word.append(t[start:stop])
                self.i = stop + 1
            elif c in "$`":
                self.word = self.word or []
                self.word.append(self.dollar())
            elif c in "<>" and t[self.i + 1 : self.i + 2] == "(":
                j = _close(t, self.i + 2, "(", ")")
                self.cur.nested.append(t[self.i + 2 : j])
                self.word = [*(self.word or ()), "$()"]
                self.i = j + 1
            elif not in_test and (m := re.compile(r"&>>?|<<<|<<-?|<>|[<>]&|>>|>\||[<>]").match(t, self.i)):
                if self.word is not None and "".join(self.word).isdigit():
                    self.word = None  # a file descriptor number
                self.end_word()
                if self.redirect:
                    raise Unreadable("two redirections in a row")
                self.redirect, self.i = m.group(0), m.end()
            elif c == "(" and self.word is not None:
                raise Unreadable("bracket inside a word")
            elif c in ";|&()\n" and not in_test:
                self.end_command()
                self.i += 1
                if c == "\n" and self.heredocs:
                    self.read_heredocs()
            elif c.isspace():
                self.end_word()
                self.i += 1
            elif c == "#" and self.word is None:
                stop = t.find("\n", self.i)
                self.i = len(t) if stop < 0 else stop
            else:
                self.word = self.word or []
                self.word.append(c)
                self.i += 1
        self.end_command()
        if self.heredocs:
            raise Unreadable("here-document does not end")
        return self.out


def _substitutions(text: str) -> list[str]:
    """Commands substituted inside text that is otherwise data."""
    probe = _Splitter(text)
    while probe.i < len(text):
        if text[probe.i] == "\\":
            probe.i += 2
        elif text[probe.i] in "$`":
            probe.dollar()
        else:
            probe.i += 1
    return probe.cur.nested


def plain_words(text: str) -> list[str] | None:
    """The argument list, if the text is one command with nothing for a shell to expand."""
    try:
        parts = [p for p in _Splitter(text).split() if p != _Simple()]
    except Unreadable:
        return None
    if len(parts) != 1 or parts[0].redirects or parts[0].nested or parts[0].stdin or re.search(r"[$*?~\[{=]", text):
        return None
    return parts[0].words


# --- reading ---------------------------------------------------------------


def _has(args: list[str], letters: str, *longs: str) -> bool:
    """Is one of these flags present, in a cluster, abbreviated, or with `=value`?"""
    for a in args:
        if a == "--":
            return False
        if a.startswith("--"):
            name = a.split("=")[0]
            if len(name) > 2 and any(opt.startswith(name) for opt in longs):
                return True
        elif a.startswith("-") and set(a[1:]) & set(letters):
            return True
    return False


def _operands(args: list[str]) -> list[str]:
    if "--" in args:
        cut = args.index("--")
        return [a for a in args[:cut] if not a.startswith("-")] + args[cut + 1 :]
    return [a for a in args if not a.startswith("-") or a == "-"]


class _Reader:
    def __init__(self) -> None:
        self.out = CommandReading()

    def bad(self, what: str) -> None:
        self.out.destructive.append(what)

    def dunno(self, what: str) -> None:
        self.out.unknown.append(what)

    def write(self, path: str, cwd: str, *, gone: bool = False) -> None:
        path = re.sub(r"\$\(\)|\$\{\}|\$\w*", "*", path)
        full = posixpath.normpath(path if path[:1] in ("/", "~", "*") else posixpath.join(cwd, path))
        if re.match(r"/dev/(?!(null|zero|stdout|stderr|tty|fd/.*)$)", full):
            self.bad(f"write to device {full}")
        elif not full.rsplit("/", 1)[-1].strip("*"):
            self.dunno("writes to a path named only by a variable or wildcard")
        self.out.writes.append((full, gone))

    def text(self, text: str, cwd: str, depth: int, bulk: bool = False) -> None:
        if depth > MAX_DEPTH or len(text) > MAX_CHARS:
            return self.dunno("too long or nested too deeply to read")
        try:
            parts = _Splitter(text).split()
        except Unreadable as exc:
            return self.dunno(f"cannot parse: {exc}")
        for part in parts:
            for inner in part.nested:
                self.text(inner, cwd, depth + 1)
            for path in part.redirects:
                self.write(path, cwd)
            cwd = self.simple(list(part.words), part.stdin, cwd, depth, bulk)

    def simple(self, words: list[str], stdin: list[str], cwd: str, depth: int, bulk: bool = False) -> str:
        """Read one command; return the working directory after it."""
        while words:
            head = words[0]
            name = posixpath.basename(head).lower()
            if re.match(r"[A-Za-z_]\w*\+?=", head) or head in _KEYWORDS:
                words.pop(0)
                continue
            if name not in _WRAPPERS:
                break
            words.pop(0)
            if name in ("sudo", "doas"):
                self.dunno(f"{name} runs as another user")
            while words and words[0].startswith("-") and len(words[0]) > 1:
                opt = words.pop(0)
                if opt == "--":
                    break
                if name == "command" and opt in ("-v", "-V"):
                    return cwd
                if name == "env" and (opt.startswith("-S") or opt.startswith("--split-string")):
                    value = opt[2:] if opt.startswith("-S") else opt.partition("=")[2]
                    self.text(" ".join([value, *words]), cwd, depth + 1, bulk)
                    return cwd
                at = next((k for k, ch in enumerate(opt[1:], 1) if ch in _WRAPPERS[name]), 0) if not opt.startswith("--") else 0
                if words and (opt in _LONG_WITH_VALUE or (at and at == len(opt) - 1)):
                    words.pop(0)
            if name in ("timeout", "gtimeout") and words:
                words.pop(0)
            bulk = bulk or name == "xargs"
        if not words or words[0] in ("for", "select", "case"):
            return cwd
        prog, args = words[0], words[1:]
        name = posixpath.basename(prog).lower()
        if "$" in prog:
            self.dunno("the program is named by a variable")
        elif name in ("cd", "pushd"):
            where = (_operands(args) or ["$HOME"])[0]
            return where if where[:1] in ("/", "~", "$") else posixpath.join(cwd, where)
        elif name == "git":
            self.git(args, cwd)
        elif name in SHELLS:
            self.shell(args, stdin, cwd, depth, bulk)
        elif name in ("eval", "trap"):
            self.text(" ".join(args if name == "eval" else args[:1]), cwd, depth + 1, bulk)
        elif name in ("rm", "unlink"):
            for path in _operands(args):
                self.write(path, cwd, gone=True)
            if bulk or _has(args, "rR", "--recursive"):
                self.bad("rm of many files" if bulk else "rm -r")
            else:
                self.dunno("rm deletes files")
        elif _DESTROYERS.fullmatch(name):
            self.bad(name)
        elif name == "find":
            self.find(args, cwd, depth)
        elif name in _READERS or name in ("popd", "sort", "awk", "gawk", "sed", "yq"):
            self.reader(name, args, cwd)
        elif name in _WRITERS:
            self.writer(name, args, cwd)
        elif re.fullmatch(r"(python|node)[\d.]*", name):
            self.interpreter(name, args, stdin)
        elif name == "uv" and args[:1] == ["run"]:
            rest = args[1:]
            while rest and rest[0].startswith("-"):
                rest = rest[2:] if re.match(r"(-p|--(python|with[\w-]*|project|directory|extra|group|env-file|index-url|package))$", rest[0]) else rest[1:]
            self.simple(rest, stdin, cwd, depth, bulk)
        elif name in _RUNNERS:
            self.runner(name, args, stdin, cwd, depth)
        else:
            self.other(prog, name, args, stdin, cwd)
        return cwd

    def reader(self, name: str, args: list[str], cwd: str) -> None:
        if name in ("sed", "yq") and _has(args, "i", "--in-place", "--inplace"):
            for path in _operands(args):
                self.write(path, cwd)
        if name in ("awk", "gawk") and re.search(r"system\s*\(|getline|[|>]\s*\"", " ".join(args)):
            self.dunno("awk program that runs commands or writes files")
        self.output_option(args, cwd, short=name == "sort")

    def output_option(self, args: list[str], cwd: str, *, short: bool = False) -> None:
        for k, a in enumerate(args):
            if a.startswith("--output="):
                self.write(a.partition("=")[2], cwd)
            elif (a == "--output" or (short and a == "-o")) and k + 1 < len(args):
                self.write(args[k + 1], cwd)

    def writer(self, name: str, args: list[str], cwd: str) -> None:
        names = _operands(args)
        if name in ("mkdir", "touch", "tee", "rmdir"):
            for path in names:
                self.write(path, cwd, gone=name == "rmdir")
            return
        if name == "mv":
            for path in names[:-1]:
                self.write(path, cwd, gone=True)
        dest = next((args[k + 1] for k, a in enumerate(args[:-1]) if a in ("-t", "--target-directory")), None) or next(
            (a.partition("=")[2] for a in args if a.startswith("--target-directory=")), names[-1] if names else "."
        )
        self.write(dest, cwd)
        for src in names:
            if src != dest:
                self.write(posixpath.join(dest, posixpath.basename(src.rstrip("/"))), cwd)

    def find(self, args: list[str], cwd: str, depth: int) -> None:
        for k, a in enumerate(args):
            if a == "-delete":
                self.bad("find -delete")
            elif a in ("-exec", "-execdir", "-ok", "-okdir"):
                rest = args[k + 1 :]
                end = next((n for n, w in enumerate(rest) if w in (";", "+")), len(rest))
                self.simple(rest[:end], [], cwd, depth, bulk=True)
            elif a.startswith("-fprint") or a == "-fls":
                self.write((args[k + 1 :] or ["$"])[0], cwd)

    def shell(self, args: list[str], stdin: list[str], cwd: str, depth: int, bulk: bool) -> None:
        wants_script = False
        rest = list(args)
        while rest and rest[0][:1] in ("-", "+") and len(rest[0]) > 1:
            opt = rest.pop(0)
            if opt == "--":
                break
            if not opt.startswith("--"):
                wants_script = wants_script or "c" in opt
                if opt[-1] in "oO" and rest:
                    rest.pop(0)
        if wants_script and rest:
            self.text(rest[0], cwd, depth + 1, bulk)
        elif not rest and stdin:
            for body in stdin:
                self.text(body, cwd, depth + 1, bulk)
        elif not rest or "-s" in args:
            self.dunno("a shell reading commands this text does not show")

    def interpreter(self, name: str, args: list[str], stdin: list[str]) -> None:
        python = name.startswith("python")
        rest, code, script = list(args), False, ""
        while rest and rest[0].startswith("-") and rest[0] != "-":
            opt = rest.pop(0)
            if not python:
                code = code or re.match(r"-(e|p|pe|-eval|-print)\b", opt) is not None
                if opt in ("-r", "--require", "--import") and rest:
                    rest.pop(0)
                continue
            for k, ch in enumerate(opt[1:], 1):
                if ch in "WX" or opt.startswith("--"):
                    if k == len(opt) - 1 and rest:
                        rest.pop(0)
                    break
                if ch == "c":
                    code = True
                elif ch == "m":
                    script = opt[k + 1 :] or (rest[0] if rest else "")
                if ch in "cm":
                    rest = []
                    break
        if (code or stdin) and _CODE_DESTROYS.search(" ".join([*args, *stdin])):
            self.bad("inline code that deletes")
        elif script in ("pip", "ensurepip", "venv") or code or ((not rest or rest[0] == "-") and not script and args[-1:] not in (["--version"], ["-V"])):
            self.dunno(f"{name} running code this text does not name as a file")

    def runner(self, name: str, args: list[str], stdin: list[str], cwd: str, depth: int) -> None:
        allowed = _RUNNERS[name]
        rest = list(args)
        while rest and rest[0][:1] in ("-", "+"):
            rest = rest[2:] if rest[0] in _RUNNER_VALUE_OPTIONS else rest[1:]
        if rest[:1] == ["run"] and name in ("npm", "pnpm", "yarn"):
            rest = rest[1:]
        if allowed is None or (not rest and (name == "make" or _has(args, "", "--version", "--help"))):
            return
        if not rest or not re.fullmatch(allowed, rest[0]) or (name == "make" and not all(re.fullmatch(allowed, w) for w in _operands(rest))):
            self.dunno(f"{name} {rest[0] if rest else ''}".strip())
        elif name in ("lake", "lakew") and rest[0] == "env":
            self.simple(rest[1:], stdin, cwd, depth)

    def other(self, prog: str, name: str, args: list[str], stdin: list[str], cwd: str) -> None:
        names = _operands(args)
        if _CODE_DESTROYS.search(" ".join([*args, *stdin])) or any(_DESTROY_SUBCOMMAND.fullmatch(a) for a in names[:2]):
            return self.bad(f"{name} deleting or wiping")
        if name == "rsync" and any(a.startswith(("--del", "--remove-source")) for a in args):
            return self.bad("rsync --delete")
        if name in ("perl", "ruby", "patch"):
            for path in names:
                self.write(path, cwd)
        for a in args if name == "dd" else ():
            if a.startswith("of="):
                self.write(a[3:], cwd)
        named_file = "/" in prog and not re.match(r"(/usr|/opt/homebrew)?/s?bin/", prog)
        if not (name in ("source", ".") and names) and not (named_file and name not in PROGRAMS):
            self.dunno(f"{name[:40]} is not on the list")

    def git(self, args: list[str], cwd: str) -> None:
        rest = list(args)
        while rest and rest[0].startswith("-"):
            opt = rest.pop(0)
            if opt in ("--version", "--help", "-v", "-h"):
                return
            if opt in ("-C", "-c", "--git-dir", "--work-tree", "--namespace", "--exec-path") and rest:
                value = rest.pop(0)
                if opt == "-C":
                    cwd = value if value[:1] in ("/", "~", "$") else posixpath.join(cwd, value)
                elif opt == "-c" and not re.fullmatch(r"(color|user)\..*|[\w.-]+(=(true|false|\d*))?", value):
                    self.dunno("git -c setting that may run a program")
        if not rest:
            return
        sub, a = rest[0].lower(), rest[1:]
        names = _operands(a)
        first = names[0] if names else ""
        self.output_option(a, cwd)
        dry = "-n" in a or "--dry-run" in a or (sub == "clean" and _has(a, "n"))
        if sub in ("mv", "rm", "checkout", "restore"):
            for path in names:
                self.write(path, cwd, gone=sub in ("mv", "rm"))
        # subcommand -> (does this form destroy?, is this form ordinary?)
        forms = {
            "push": (_has(a, "fd", "--force", "--force-with-lease", "--force-if-includes", "--mirror", "--delete", "--prune") or any(n[0] in "+:" for n in names if n), False),
            "reset": (_has(a, "", "--hard", "--merge"), False),
            "clean": (_has(a, "f", "--force"), False),
            "checkout": (
                "--" in a or _has(a, "fB", "--force", "--ours", "--theirs", "--pathspec-from-file") or first == "."
                or (len(names) > 1 and not _has(a, "bt", "--track", "--orphan")),
                _has(a, "b"),
            ),
            "switch": (_has(a, "fC", "--force", "--discard-changes", "--force-create"), True),
            "restore": (not _has(a, "S", "--staged") or _has(a, "W", "--worktree"), True),
            "branch": (_has(a, "DfMC", "--force"), not _has(a, "dmc", "--delete", "--move", "--copy")),
            "worktree": (first == "remove" and _has(a, "f", "--force"), first in ("list", "add")),
            "stash": (first in ("drop", "clear"), first in ("list", "show")),
            "reflog": (first in ("expire", "delete"), True),
            "update-ref": (_has(a, "d", "--delete"), False),
            "gc": (_has(a, "", "--prune"), False),
            "prune": (True, False),
            "rm": (_has(a, "rf", "--force"), False),
            "filter-branch": (True, False),
            "filter-repo": (True, False),
            "tag": (_has(a, "df", "--delete", "--force"), True),
            "remote": (False, first in ("", "show", "get-url")),
            "config": (False, any(w.startswith("--get") or w in ("-l", "--list") for w in a) or first in ("get", "list")),
            "fetch": (False, not _has(a, "fp", "--force", "--prune") and not any(n[0] in "+:" for n in names if n)),
            "apply": (False, _has(a, "", "--check", "--stat", "--numstat", "--summary")),
        }
        if sub == "commit":
            self.out.commits = True
        elif sub not in _GIT_READS and not (dry and sub in ("push", "clean", "prune", "rm")) and not (sub == "rm" and "--cached" in a):
            destroys, ordinary = forms.get(sub, (False, False))
            if destroys:
                self.bad(f"git {sub}")
            elif not ordinary:
                self.dunno(f"git {sub[:40]}")


def read_command(text: str) -> CommandReading:
    """What this command text would visibly do. Nothing is executed."""
    reader = _Reader()
    try:
        reader.text(text, "", 0)
    except RecursionError:
        reader.dunno("nested too deeply to read")
    return reader.out


def looks_like_command(text: str) -> bool:
    """Would a person read this text as a command or SQL write rather than as a path or a sentence?"""
    if _SQL_WRITE.match(text):
        return True
    joined = re.search(r"[;&|\n`]|\$\(|[<>]", text) is not None
    for piece in re.split(r"[;&|\n()`]", text[:MAX_CHARS]):
        words = [w for w in re.sub(r"[\"'\\]", "", piece).split() if not re.match(r"[A-Za-z_]\w*=", w)]
        if not words:
            continue
        name = words[0] if words[0] in PROGRAMS else words[0].lower()
        if "/" in name:
            name = posixpath.basename(name) if name[0] in "./" else ""
        if name not in PROGRAMS and not re.fullmatch(r"python[\d.]+", name):
            continue
        if name in _WORDS:
            if words[0] != words[0].lower():
                continue  # "Read a.md" is a sentence
            if joined or any(re.match(r"-\w|--\w", w) or re.search(r"[/*$]|\w\.\w", w) for w in words[1:]):
                return True
        elif len(words) > 1 or joined:
            return True
    return False


def destruction_in_prose(text: str) -> list[str]:
    """Destructive commands quoted inside a sentence, such as "tidy up, then run git reset --hard"."""
    plain = re.sub(r"[,.:](?=\s|$)", " ; ", re.sub(r"[\"'`]", "", text[:MAX_CHARS]))
    found: list[str] = []
    for m in list(re.finditer(r"(?<![\w/.-])(rm|git|find|dd|truncate|shred|mkfs[\w.]*)\s", plain))[:20]:
        found.extend(why for why in read_command(plain[m.start() :]).destructive if why != "git checkout")
    return found


def destroys_by_sql(text: str) -> bool:
    return _SQL_WRITE.match(text) is not None and _CODE_DESTROYS.search(text) is not None
