"""Read shell command text and say what it would visibly do.

`read_command(text)` splits the text the way a POSIX shell would (quotes,
operators, newlines, comments, here-documents, `$(...)`, backticks), looks
through wrappers (`sudo`, `env`, `xargs`, `find -exec`, `sh -c`, `eval` ...) and
decides on program, subcommand and flags. It never runs anything.

What this is not: a complete list, or a sandbox. Aliases, functions, scripts,
makefiles, hooks and programs it has never heard of can do anything. Three
rules point in the safe direction:

- Text that cannot be parsed, whose program is not on a list, or that uses a
  construct this module does not follow (arithmetic, process substitution,
  `[[ ... ]]` next to other commands, wildcards or braces on a written path, a
  variable naming a program) is reported as `unknown`, never as harmless.
- Destructive wording anywhere in the raw text (`danger`) counts as destructive
  unless every command in the text only reads, or is a commit whose message it is.
- Work is bounded: text beyond a fixed size is not read further, and is `unknown`.

A script named on the command line (`python3 a.py`, `bash a.sh`, `make test`,
`./tool`) is counted as ordinary although its contents are not read.

`shlex` alone is not used because it cannot tell a quoted `";"` from an operator
and does not see `$(...)`. Pure Python 3.11+ standard library.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import posixpath
import re

MAX_CHARS = 20000
MAX_TOTAL_CHARS = 200000  # over all nested pieces of one text
MAX_DEPTH = 6
MAX_WRITES = 400
MAX_FOLDERS = 8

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
    "wait jobs exit return break continue shift man lsof vm_stat sw_vers mktemp pbcopy ulimit history".split()
)
# Write ordinary local files. What they write is checked against the protected paths.
_WRITERS = frozenset("mkdir touch cp mv ln tee rmdir install".split())
# Build and test tools: regex the first word after the options must match (None: any use is ordinary).
_RUNNERS = {
    "pytest": None, "lean": None, "ruff": None, "mypy": None, "pyright": None, "tsc": None, "eslint": None,
    "cargo": r"check|build|test|clippy|fmt|run|bench|doc|tree|metadata", "lake": r"build|test|lint|env|exe", "lakew": r"build|test|lint|env|exe",
    "make": r"(test|check|build|lint|all|help).*", "go": r"test|build|vet|fmt|list|version|env",
    "npm": r"(test|typecheck|lint|build|check|ls|list).*", "pnpm": r"(test|typecheck|lint|build|check|ls|list).*",
    "yarn": r"(test|typecheck|lint|build|check|list).*", "shellcheck": None,
}
# Forms of other tools that only show something: the arguments must match.
_TOOL_READS = {
    "gh": r"(pr|issue|run|release|workflow|repo) (view|list|status|diff|checks)\b.*|auth status",
    "pip": r"(list|show|freeze|check)\b.*", "pip3": r"(list|show|freeze|check)\b.*", "brew": r"(list|info|outdated|--prefix)\b.*",
    "docker": r"(ps|images|logs|inspect|version|info)\b.*", "tar": r"-?t[vzjJ]*|-?[vzjJ]*t[vzjJ]*f \S+", "unzip": r"-l \S+",
    "elan": r"show", "agy": r"models", "black": r"--check\b.*", "kill": r"-0 \d+",
}
_RUNNER_VALUE_OPTIONS = frozenset("--manifest-path --color --config -d --dir -C --filter -F -w --prefix -j -f".split())
_DESTROYERS = re.compile(r"(shred|srm|wipefs|truncate|mkfs.*|newfs.*|rm_rf|wipe|nuke|destroy)")
_DESTROY_SUBCOMMAND = re.compile(r"(destroy|wipe|nuke|purge|erase\w*)", re.IGNORECASE)
_CODE_DESTROYS = re.compile(
    r"shutil\.rmtree|os\.(remove|unlink|rmdir)|\.unlink\(|rmSync|unlinkSync|rm_rf|rm\s+-\w*[rR]|"
    r"\bdrop\s+(table|database|schema)\b|\bdelete\s+from\b|\btruncate\s+table\b",
    re.IGNORECASE,
)
_SQL_WRITE = re.compile(
    r"\s*(delete\s+from\s+\S|drop\s+\w+\s+\w|truncate\s+\w+|update\s+\S+\s+set\s|(insert|replace|merge)\s+into\s|alter\s+\w+\s+\w|"
    r"create\s+(or\s+replace\s+)?(unique\s+|temp(orary)?\s+)?(table|index|view|trigger|database|schema|role|user|function)\s+\w|"
    r"(grant|revoke)\s+[\w ,]+\s(on|to|from)\s)",
    re.IGNORECASE,
)
_SQL_START = re.compile(r"\s*(select|with|explain|begin|commit|start\s+transaction|values|pragma|set)\b", re.IGNORECASE)
_SQL_DESTROYS = re.compile(r"\b(delete\s+from\s+[\w\"`\[]|drop\s+(table|database|schema|view|index)\b|truncate\s+(table\s+)?\w)", re.IGNORECASE)
# Variables whose value some program runs, or that change which program is found.
_RUNS_VALUE = re.compile(
    r"(GIT_\w*(PAGER|EDITOR|DIFF|SSH|COMMAND|ASKPASS|PROXY|EXEC)\w*|GIT_CONFIG(_GLOBAL|_SYSTEM|_PARAMETERS)?|\w*PAGER|\w*EDITOR|VISUAL|BROWSER|SHELL|"
    r"PATH|ENV|BASH_ENV|ZDOTDIR|PROMPT_COMMAND|PS4|IFS|LESSOPEN|LESSCLOSE|MAKEFLAGS|RUSTC\w*|NODE_OPTIONS|PYTHONSTARTUP|DYLD_\w+|LD_\w+)\+?="
)
# `sed` scripts made only of printing, deleting lines and plain substitution; `w`, `e` and anything else is not followed.
_SED_ADDRESS = r"(?:\d+|\$|/(?:\\.|[^/\\\n])*/)"
_SED_COMMAND = (
    rf"(?:{_SED_ADDRESS}(?:,{_SED_ADDRESS})?)? ?!? ?(?:[pdqQ=]|s/(?:\\.|[^/\\\n])*/(?:\\.|[^/\\\n])*/[gpIi0-9]*|"
    r"s\|[^|\\\n]*\|[^|\\\n]*\|[gpIi0-9]*|s#[^#\\\n]*#[^#\\\n]*#[gpIi0-9]*)"
)
_SED_PLAIN = re.compile(rf"{_SED_COMMAND}(?: ?; ?{_SED_COMMAND})*;?")
_OTHER_PROGRAMS = frozenset(
    "git find xargs sed awk gawk sort yq cd pushd popd rm unlink dd eval trap source curl wget ssh scp rsync chmod chown chflags kill pkill "
    "killall docker kubectl terraform gh brew pip pip3 pipx psql mysql sqlite3 redis-cli tar unzip zip osascript perl ruby php launchctl elan agy black "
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
    "add mv commit-tree write-tree hash-object ls-remote".split()
)


class Unreadable(ValueError):
    """The text is not something this module can split."""


@dataclass
class _Simple:
    words: list[str] = field(default_factory=list)
    redirects: list[str] = field(default_factory=list)  # files written to
    nested: list[str] = field(default_factory=list)  # text of $(...), `...`, <(...)
    stdin: list[str] = field(default_factory=list)  # here-documents and here-strings
    odd: list[str] = field(default_factory=list)  # constructs that are not followed
    braces: bool = False  # an unquoted {a,b} or {1..3}
    from_null: bool = False  # `< /dev/null`


@dataclass
class CommandReading:
    destructive: list[str] = field(default_factory=list)
    unknown: list[str] = field(default_factory=list)
    writes: list[tuple[str, bool]] = field(default_factory=list)  # (path, the old name goes away)
    commits: bool = False
    plain: bool = True  # every command only reads or prints, or is a commit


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
        self.bare = ""  # the unquoted part of the word
        self.quoted = False
        self.in_test = False  # inside [[ ... ]]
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
            if stop := _quoted_message(t, i):
                self.i = stop
                return "$()"
            j = _close(t, i + 2, "(", ")")
            body = t[i + 2 : j]
            self.cur.nested.append(body)
            if body.startswith("("):  # $((arithmetic)), or a subshell; both can run commands inside
                self.cur.odd.append("arithmetic")
                self.take(_substitutions(body))
            elif re.search(r"(^|[\s;(])#|\bcase\b|<<", body):  # a `)` in here may not be the end
                self.cur.odd.append("comment, case or here-document inside $(...)")
            self.i = j + 1
            return "$()"
        if nxt == "{":
            j = _close(t, i + 2, "{", "}")
            self.take(_substitutions(t[i + 2 : j]))
            if re.search(r"['\"\\;\n]", t[i + 2 : j]):
                self.cur.odd.append("quotes inside ${...}")
            self.i = j + 1
            return "${}"
        if nxt == "[":
            self.cur.odd.append("arithmetic")
        self.i = i + 1
        return "$"

    def take(self, inner: _Simple) -> None:
        self.cur.nested.extend(inner.nested)
        self.cur.odd.extend(inner.odd)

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
        if "{" in self.bare and re.search(r"\{[^{}]*(,|\.\.)[^{}]*\}", self.bare):
            self.cur.braces = True
        self.bare = ""
        if not op:
            if w == "[[" and not self.quoted and not self.cur.words:
                self.in_test = True
            elif w == "]]":
                self.in_test = False
            self.cur.words.append(w)
        elif op == "<":
            self.cur.from_null = self.cur.from_null or w == "/dev/null"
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
                inner = _substitutions("\n".join(lines))
                owner.nested.extend(inner.nested)
                owner.odd.extend(inner.odd)
        self.heredocs = []

    def split(self) -> list[_Simple]:
        t = self.text
        while self.i < len(t):
            c = t[self.i]
            if self.in_test and (c in ";\n" or c.isspace() or c in "&|()"):
                self.end_word()  # `]]` may end here
            in_test = self.in_test
            if in_test and (c in ";\n" or (c == "&" and t[self.i + 1 : self.i + 2] != "&" and t[self.i - 1] != "&")):
                raise Unreadable("[[ does not end")
            if c == "\\":
                if self.i + 1 >= len(t):
                    raise Unreadable("ends in a backslash")
                if t[self.i + 1] != "\n":
                    self.word, self.quoted = self.word if self.word is not None else [], True
                    self.word.append(t[self.i + 1])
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
                self.cur.odd.append("process substitution")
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
            elif c == "(" and not in_test and self.cur.words and self.cur.words[-1] not in _KEYWORDS | {"in", "time"}:
                raise Unreadable("bracket after a word")
            elif c in ";|&()\n" and not in_test:
                if t.startswith("((", self.i) and not self.cur.words:
                    self.cur.odd.append("arithmetic")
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
                self.bare += c
                self.i += 1
        self.end_command()
        if self.in_test:
            raise Unreadable("[[ does not end")
        if self.heredocs:
            raise Unreadable("here-document does not end")
        return self.out


def _quoted_message(text: str, i: int) -> int:
    """End of `$(cat <<'WORD' ... WORD )` starting at `i`, the usual way to pass a commit message; else 0."""
    head = re.compile(r"\$\(cat <<(['\"])(\w+)\1\n").match(text, i)
    if not head:
        return 0
    stop = text.find(f"\n{head.group(2)}\n", head.end() - 1)
    tail = re.compile(r"\s*\)").match(text, stop + len(head.group(2)) + 2) if stop >= 0 else None
    return tail.end() if tail else 0


def _substitutions(text: str) -> _Simple:
    """Commands substituted inside text that is otherwise data."""
    probe = _Splitter(text)
    while probe.i < len(text):
        if text[probe.i] == "\\":
            probe.i += 2
        elif text[probe.i] in "$`":
            probe.dollar()
        else:
            probe.i += 1
    return probe.cur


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
        self.folders = [""]  # every folder a `cd` named; a subshell, `popd` or `cd -` may have undone it
        self.budget = MAX_TOTAL_CHARS

    def bad(self, what: str) -> None:
        self.out.destructive.append(what)
        self.out.plain = False

    def dunno(self, what: str) -> None:
        self.out.unknown.append(what)
        self.out.plain = False

    def write(self, path: str, cwd: str, *, gone: bool = False) -> None:
        if len(path) > 4096:
            return self.dunno("a path too long to look up")
        path = re.sub(r"\$\(\)|\$\{\}|\$\w*", "\0", path)
        if re.search(r"[*?\[{]", path):
            self.dunno("writes to a path given by a wildcard or braces")
        path = path.replace("\0", "*")
        path = re.sub(r"[*?\[{].*[*?\]}]|[*?\[{]", "*", path, flags=re.DOTALL)
        if re.match(r"/dev/(?!(null|zero|stdout|stderr|tty|fd/.*)$)", posixpath.normpath(path)):
            self.bad(f"write to device {path}")
        elif not posixpath.normpath(path).rsplit("/", 1)[-1].strip("*"):
            self.dunno("writes to a path named only by a variable or wildcard")
        if path.startswith("/dev/"):
            return
        self.out.plain = False
        for base in dict.fromkeys([cwd, *self.folders]) if path[:1] not in ("/", "~", "*") else [""]:
            if len(self.out.writes) >= MAX_WRITES:
                return self.dunno(f"writes to more than {MAX_WRITES} paths")
            base = re.sub(r"\$\(\)|\$\{\}|\$\w*", "*", base)
            self.out.writes.append((posixpath.normpath(posixpath.join(base, path)), gone))

    def cd(self, cwd: str, where: str) -> str:
        full = where if where[:1] in ("/", "~", "$") else posixpath.join(cwd, where)
        if full not in self.folders:
            if len(self.folders) >= MAX_FOLDERS:
                self.dunno("changes folder many times")
            else:
                self.folders.append(full)
        return full

    def text(self, text: str, cwd: str, depth: int, bulk: bool = False) -> None:
        self.budget -= len(text)
        if depth > MAX_DEPTH or len(text) > MAX_CHARS or self.budget < 0:
            return self.dunno("too long or nested too deeply to read")
        try:
            parts = [p for p in _Splitter(text).split() if p != _Simple()]
        except Unreadable as exc:
            return self.dunno(f"cannot parse: {exc}")
        if len(parts) > 1 and any("[[" in p.words for p in parts):
            self.dunno("[[ ... ]] next to other commands")
        for part in parts:
            for why in part.odd:
                self.dunno(why)
            for inner in part.nested:
                self.text(inner, cwd, depth + 1)
            for path in part.redirects:
                self.write(path, cwd)
            empties = part.words in ([], [":"], ["true"], ["cat", "/dev/null"])
            if (empties and any(not p.startswith("/dev/") for p in part.redirects)) or (part.from_null and "tee" in part.words):
                self.dunno("empties a file")
            cwd = self.simple(list(part.words), part.stdin, cwd, depth, bulk, part.braces)

    def assignment(self, word: str) -> None:
        name, _, value = word.partition("=")
        if _RUNS_VALUE.match(word) and value not in ("", "cat", "true", ":"):
            self.dunno("a variable that names a program to run")
        elif re.fullmatch(r"GIT_CONFIG_KEY_\d+", name) and not re.fullmatch(r"core\.fsmonitor|(color|user)\..*", value):
            self.dunno("git setting that may run a program")
        elif re.search(r"\s", value):
            self.out.plain = False  # a later command may run it

    def simple(self, words: list[str], stdin: list[str], cwd: str, depth: int, bulk: bool = False, braces: bool = False) -> str:
        """Read one command; return the working directory after it."""
        while words:
            head = words[0]
            name = posixpath.basename(head).lower()
            if re.match(r"[A-Za-z_]\w*\+?=", head):
                self.assignment(words.pop(0))
                continue
            if head in _KEYWORDS:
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
                if name == "env" and (re.match(r"-\w*S", opt) or opt.startswith("--split-string")):
                    value = opt.partition("S")[2] if not opt.startswith("--") else opt.partition("=")[2]
                    self.text(" ".join([value, *words]), cwd, depth + 1, bulk)
                    return cwd
                if name == "time" and opt.startswith("-o"):
                    self.write(opt[2:] or (words[0] if words else "$"), cwd)
                if opt.startswith("--") and "=" not in opt and opt not in _LONG_WITH_VALUE:
                    self.dunno(f"{name} {opt[:40]}")
                at = next((k for k, ch in enumerate(opt[1:], 1) if ch in _WRAPPERS[name]), 0) if not opt.startswith("--") else 0
                if words and (opt in _LONG_WITH_VALUE or (at and at == len(opt) - 1)):
                    words.pop(0)
            if name in ("timeout", "gtimeout") and words:
                words.pop(0)
            if name == "xargs":
                bulk = True
            elif bulk and not words:
                self.dunno(f"{name} running words this text does not show")
        if not words or words[0] in ("for", "select", "case"):
            return cwd
        prog, args = words[0], words[1:]
        name = posixpath.basename(prog).lower()
        reads = name in _READERS or name in ("popd", "sort", "awk", "gawk", "sed", "yq")
        if name not in ("cd", "pushd", "git", "find") and (not reads or name in ("sed", "yq")):
            self.out.plain = False
        edits = name in ("sed", "yq", "awk", "gawk", "sort") and _has(args, "io", "--in-place", "--inplace", "--include", "--output")
        if (bulk or braces) and (edits or not reads) and not (name == "rm" and bulk):
            self.dunno(f"{name[:40]} with arguments this text does not spell out")
        if "$" in prog:
            self.dunno("the program is named by a variable")
        elif name in ("cd", "pushd"):
            return self.cd(cwd, (_operands(args) or ["$HOME"])[0])
        elif name == "git":
            self.git(args, cwd)
        elif name in SHELLS or (name in ("source", ".") and args and (args[0].startswith("/dev/") or args[0] == "-")):
            self.shell(args, stdin, cwd, depth, bulk)
        elif name in ("eval", "trap"):
            body = " ".join(args if name == "eval" else args[:1])
            if "$" in body and name == "eval":
                self.dunno("eval of a variable")
            self.text(body, cwd, depth + 1, bulk)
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
        elif reads:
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
        names = _operands(args)
        if name in ("sed", "yq") and _has(args, "i", "--in-place", "--inplace"):
            for path in names:
                self.write(path, cwd)
        if name == "sed":
            self.sed(args, names)
        elif name in ("awk", "gawk"):
            self.awk(args)
        elif name in ("export", "declare", "local", "read"):
            for a in args:
                if "=" in a:
                    self.assignment(a)
        elif name in ("uniq", "xxd"):
            for path in names[1:]:
                self.write(path, cwd)
        runs = {"jobs": r"-x", "man": r"-\w*[PHCM]|--(pager|html|config)", "less": r"\+.*!|-\w*[oOkT]|--", "more": r"\+.*!", "rg": r"--pre\b", "hostname": r"\w"}
        if name in runs and any(re.match(runs[name], a) for a in args):
            self.dunno(f"{name} option that may run a program or change something")
        self.output_option(args, cwd, short=name in ("sort", "tree", "base64"))

    def sed(self, args: list[str], names: list[str]) -> None:
        scripts: list[str] = []
        for k, a in enumerate(args):
            if re.fullmatch(r"-[nErsuzil]*e|--expression", a) and k + 1 < len(args):
                scripts.append(args[k + 1])
            elif a.startswith("--expression="):
                scripts.append(a.partition("=")[2])
            elif re.match(r"-[nErsuzil]*[ef]|--(file|expr)", a):
                self.dunno("sed script this text does not show")
        for script in scripts or [n for n in names if n][:1]:
            if len(script) > 2000 or not _SED_PLAIN.fullmatch(script):
                self.dunno("sed script that is not plain printing, deleting or substitution")

    def awk(self, args: list[str]) -> None:
        program = re.sub(r'"[^"\n]*"', " ", " ".join(args))
        pieces = [p.partition("print")[2] for p in re.split(r"[;{}\n]", program) if "print" in p]
        if re.search(r"system\s*\(|getline|@", program) or any("|" in p or ">" in p for p in pieces):
            self.dunno("awk program that runs commands or writes files")
        if any(re.match(r"-i|--in", a) for a in args):
            self.dunno("awk that includes code or edits in place")

    def output_option(self, args: list[str], cwd: str, *, short: bool = False) -> None:
        for k, a in enumerate(args):
            if a.startswith("--output="):
                self.write(a.partition("=")[2], cwd)
            elif a == "--output" and k + 1 < len(args):
                self.write(args[k + 1], cwd)
            elif short and (m := re.match(r"-[A-Za-z]*?o(.*)", a, re.DOTALL)):
                self.write(m.group(1) or (args[k + 1 :] or ["$"])[0], cwd)

    def writer(self, name: str, args: list[str], cwd: str) -> None:
        names = _operands(args)
        if "/dev/null" in names[:-1]:
            self.dunno("replaces a file with nothing")
        if name in ("mkdir", "touch", "tee", "rmdir"):
            for path in names:
                self.write(path, cwd)
            return
        dest = next((args[k + 1] for k, a in enumerate(args[:-1]) if a in ("-t", "--target-directory")), None) or next(
            (a.partition("=")[2] for a in args if a.startswith("--target-directory=")), names[-1] if names else "."
        )
        sources = [n for n in names if n != dest]
        if name == "mv":
            for path in sources:
                self.write(path, cwd, gone=True)
        folders = name == "cp" and _has(args, "rRa", "--recursive", "--archive")  # may land on a whole folder
        self.write(dest, cwd, gone=folders and any(re.search(r"/\.?$", n) for n in sources))
        for src in sources:
            self.write(posixpath.join(dest, posixpath.basename(src.rstrip("/"))), cwd, gone=folders)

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
            elif k and re.fullmatch(r"\$\w*|\$\{\}|\$\(\)", a) and not args[k - 1].startswith("-"):
                self.dunno("find with an option held in a variable")

    def shell(self, args: list[str], stdin: list[str], cwd: str, depth: int, bulk: bool) -> None:
        wants_script = False
        rest = list(args)
        while rest and rest[0][:1] in ("-", "+") and len(rest[0]) > 1:
            opt = rest.pop(0)
            if opt == "--":
                break
            if opt in ("--rcfile", "--init-file") and rest:
                rest.pop(0)
                self.dunno("a shell start-up file")
            elif opt.startswith("--") and opt not in ("--norc", "--noprofile", "--login", "--posix", "--version", "--help"):
                self.dunno(f"shell option {opt[:40]}")
            elif not opt.startswith("--"):
                wants_script = wants_script or "c" in opt
                if opt[-1] in "oO" and rest:
                    rest.pop(0)
        if wants_script and rest:
            self.text(rest[0], cwd, depth + 1, bulk)
        elif stdin and (not rest or rest[0].startswith("/dev/") or rest[0] == "-"):
            for body in stdin:
                self.text(body, cwd, depth + 1, bulk)
        elif not rest or bulk or "-s" in args or rest[0].startswith("/dev/") or "$" in rest[0] or not re.search(r"[./]", rest[0]):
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
                code = code or "data:" in opt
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
        first = rest[0] if rest else ""
        runs_text = script in ("pip", "ensurepip", "venv", "timeit", "pdb", "cProfile", "profile", "trace", "runpy", "code")
        if (code or stdin or runs_text) and _CODE_DESTROYS.search(" ".join([*args, *stdin])):
            self.bad("inline code that deletes")
        elif (runs_text or code or first.startswith("/dev/") or re.fullmatch(r"\$\w*|\$\{\}|\$\(\)", first) or any("data:" in a for a in args if not python)
              or (first and not re.search(r"[./$]", first) and not script) or (first in ("", "-") and not script and args[-1:] not in (["--version"], ["-V"]) and "--test" not in args)):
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
        if name in PROGRAMS and (args == ["--version"] or re.fullmatch(_TOOL_READS.get(name, r"(?!)"), " ".join(args))):
            return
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
        # A program of the project's own, named by a relative path, is a script like any other: not read, and counted as ordinary.
        own = "/" in prog and prog[0] not in "/~" and not re.search(r"(^|/)\.?s?bin/|node_modules", prog)
        script = re.search(r"\.(sh|bash|zsh|py|mjs|js)$", prog) is not None
        sourced = name in ("source", ".") and bool(names) and "$" not in names[0]
        if not sourced and not ((own or script) and name not in PROGRAMS):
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
                elif opt == "-c" and not re.fullmatch(r"(color|user)\..*|core\.pager=(cat)?|[\w.-]+(=(true|false|\d*))?", value):
                    self.dunno("git -c setting that may run a program")
        if any(w.startswith(("--upload-pack", "--receive-pack", "--exec", "--open-files-in-pager", "--ext-diff", "-O", "ext::")) for w in rest):
            self.dunno("git option that runs a program")
        if not rest:
            return
        sub, a = rest[0].lower(), rest[1:]
        names = _operands(a)
        first = names[0] if names else ""
        self.output_option(a, cwd)
        flags = [w for w in (a[: a.index("--")] if "--" in a else a) if w.startswith("-")]
        # A dry run only when every flag is one this line knows; `-e -n` and `-o -n` give `-n` away as a value.
        dry = all(re.fullmatch(r"-[dfinqruvxX]+|--(dry-run|force|quiet|tags|follow-tags|all|set-upstream|porcelain|verbose|delete|prune|mirror)", w) for w in flags) and any(
            w == "--dry-run" or re.fullmatch(r"-\w*n\w*", w) for w in flags
        )
        if sub == "checkout":
            a = ["-b" if re.match(r"-b.", w) else w for w in a]
        if sub not in _GIT_READS and sub != "commit" and any(w.startswith("$") for w in a):
            self.dunno("git argument held in a variable, which may be an option")
        if sub not in _GIT_READS - {"add", "mv"} and sub != "commit":
            self.out.plain = False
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
            "worktree": ((first == "remove" and _has(a, "f", "--force")) or (first == "add" and _has(a, "B")), first in ("list", "add")),
            "submodule": (False, first in ("", "status", "summary")),
            "notes": (False, first in ("", "list", "show")),
            "bisect": (False, first == "log"),
            "archive": (False, not _has(a, "o", "--output", "--exec", "--remote")),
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
            "config": (False, any(w.startswith("--get") or w in ("-l", "--list") for w in a) or first in ("get", "list") or (len(a) == 1 and a == names)),
            "fetch": (False, not _has(a, "fp", "--force", "--prune") and not any(n[0] in "+:" for n in names if n)),
            "apply": (False, _has(a, "", "--check", "--stat", "--numstat", "--summary")),
        }
        if sub == "commit":
            self.out.commits = True
        elif sub not in _GIT_READS and not (dry and sub in ("push", "clean", "prune", "rm")) and not (sub == "rm" and "--cached" in flags):
            destroys, ordinary = forms.get(sub, (False, False))
            if destroys:
                self.bad(f"git {sub}")
            elif not ordinary:
                self.dunno(f"git {sub[:40]}")
        elif sub == "mv" and _has(a, "f", "--force"):
            self.dunno("git mv -f overwrites a file")


def read_command(text: str) -> CommandReading:
    """What this command text would visibly do. Nothing is executed."""
    reader = _Reader()
    try:
        reader.text(text, "", 0)
    except RecursionError:
        reader.dunno("nested too deeply to read")
    if not reader.out.plain and not reader.out.destructive and (why := danger(text, loose=True)):
        reader.bad(f"destructive wording in text that does more than read: {why}")
    return reader.out


_GIT_FORCES = {  # subcommand -> the later word (lower case) that makes it destructive
    "push": r"--force.*|-[a-z]*[fd][a-z]*|--mirror|--delete|--prune|[+:].+", "reset": r"--hard", "clean": r"-[a-z]*f[a-z]*|--force",
    "stash": r"drop|clear", "branch": r"--force", "worktree": r"--force|-f", "checkout": r"--|\.|-f|--force", "restore": r"\.",
    "filter-branch": r".*", "reflog": r"expire|delete", "gc": r"--prune.*",
}
_GIT_WORDS = frozenset(_GIT_FORCES) | _GIT_READS | {"commit", "merge", "rebase", "tag", "fetch", "pull", "switch", "config", "remote", "rm"}


def danger(text: str, *, loose: bool = False) -> str:
    """The first destructive wording in raw text, quotes ignored, or "". One pass over the text, whatever its length.

    `loose` also counts `wipe`, `destroy` and `nuke` inside a name such as `wipe.sh`.
    """
    plain = re.sub(r"[\"'`“”‘’\\]", "", text).translate(_FLATTEN)
    if m := _DANGER_PHRASE.search(plain) or (re.search(r"\b(wipe|destroy|nuke)\b", plain, re.IGNORECASE) if loose else None):
        return m.group(0)
    prog = sub = ""
    for m in re.finditer(r"[;&|\n]|[^\s;&|]+", plain):
        raw = m.group(0)
        word = (raw.rstrip(".,:!?") or raw).lower()
        if raw in ";&|\n":
            prog = sub = ""
        elif name := re.search(r"(?:^|[^a-z0-9_.-])(rm|git|find|dd)$|^(rm|git|find|dd)$", word):
            prog, sub = name.group(1) or name.group(2), ""
        elif prog == "git" and not sub:
            sub = word if word in _GIT_WORDS else ""
        elif prog == "git" and (re.fullmatch(_GIT_FORCES.get(sub, r"(?!)"), word) or (sub == "branch" and re.fullmatch(r"-\w*[DMf]\w*", raw))):
            return f"git {sub} {word[:40]}"
        elif prog == "rm" and re.fullmatch(r"-[a-z]*r[a-z]*|--recursive", word):
            return f"rm {word[:40]}"
        elif (prog == "find" and word == "-delete") or (prog == "dd" and word.startswith(("if=", "of=/dev/"))):
            return f"{prog} {word[:40]}"
    return ""


# Brackets and non-ASCII text separate words; a comma, colon or full stop separates commands only before a space.
_DANGER_PHRASE = re.compile(
    r"\brm\s+-[a-z]*r|\brm_rf\b|\bshutil\.rmtree\b|\bgit\s+reset\s+--hard\b|\bgit\s+clean\s+-[a-z]*f|\bdrop\s+(table|database|schema)\b|"
    r"\btruncate\s+table\b|\bmkfs\b|\bdd\s+if=|(?<!\S)(wipe|destroy|nuke)(?=[.,:;!?]*(\s|$))",
    re.IGNORECASE,
)


class _Flatten(dict):
    def __missing__(self, code: int) -> str:
        return " " if code > 127 or chr(code) in "(){}$" else chr(code)


_FLATTEN = _Flatten({ord(c): "-" for c in "‐‑‒–—―−"} | {ord(c): ";" for c in "，。；：、！？"})


def looks_like_command(text: str) -> bool:
    """Would a person read this text as a command or SQL write rather than as a path or a sentence?"""
    if any(_SQL_WRITE.match(part) for part in _without_sql_comments(text[:MAX_CHARS]).split(";")):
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


_DESTROY_VERBS = frozenset(
    "rm rb rmi del delete destroy remove purge erase clean kill trash drop reset wipe prune uninstall down stop terminate revoke empty".split()
)
_SENTENCE_WORDS = frozenset("the an to of is are how what why which for in do does and or with from on about".split())


def may_be_command(text: str, *, strict: bool) -> bool:
    """Could text given to a read-named action be a command for a program this module has not heard of?

    `strict` takes any lower-case phrase as one; otherwise it needs a flag, an operator, or a deleting verb outside a sentence.
    """
    words = text[:MAX_CHARS].split()
    if all(re.match(r"\s*(select\b|$)", part, re.IGNORECASE) for part in text[:MAX_CHARS].split(";")):
        return False  # an SQL question
    if len(words) < 2:
        return strict and re.search(r"[;&|<>$`(){}]", text[:MAX_CHARS]) is not None
    if re.match(r"\w+=", words[0]):
        return True
    if any(re.match(r"-\w|--\w", w) for w in words[1:]) or re.search(r"[;&|<>`]|\$[({\w]", text[:MAX_CHARS]):
        return re.match(r"[\w./~$(){}<>\[-]", text) is not None and words[0].isascii()
    if not re.fullmatch(r"[a-z0-9_./~+-]+", words[0]) or re.fullmatch(r"\w[\w.-]*/.*\w\.\w{1,5}", text.strip()):
        return False  # a sentence, or a file name with spaces in it
    return strict or (not _SENTENCE_WORDS.intersection(words) and any(re.split(r"[:=]", w)[-1] in _DESTROY_VERBS for w in words))


def _without_sql_comments(text: str) -> str:
    out, i = [], 0
    while (start := text.find("/*", i)) >= 0 and (stop := text.find("*/", start + 2)) >= 0:
        out.append(text[i:start])
        i = stop + 2
    return re.sub(r"--[^\n]*", " ", " ".join([*out, text[i:]]))


def destroys_by_sql(text: str) -> bool:
    """Is this SQL, by its first words, with a delete, drop or truncate in any of its statements?"""
    bare = _without_sql_comments(text)
    return any(
        (_SQL_WRITE.match(form) or _SQL_START.match(form)) and _SQL_DESTROYS.search(form) is not None for form in (text, bare)
    )
