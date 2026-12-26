"""Short, closed rules for command text given to the action gate. Reads text; runs nothing.

- `command_in` says whether an action asks for a command at all.
- `cleared` accepts only one line of plain words joined by `&&`, `;` or `|`, in which every
  command and every option is on the list below (plus single-level unwrapping of quoted
  `sh -c` / `bash -c`). It permits by name: an option that is not listed (one that runs a
  program or writes a file, say) is refused without being recognised.
- A test runner runs whatever code it is pointed at, so its paths must stay inside the project.
- `secret_in` finds places where keys and passwords usually live, by name. It does not see a secret
  under another name, or one met by a search through a whole folder.
- `destroys`, `commits` and `written_paths` look for a few forms in their simplest spelling.
  They miss other spellings. That costs a block, not a clearance: such text is not `cleared`.
"""

from __future__ import annotations

from fnmatch import fnmatchcase
import posixpath
import re

MAX_CHARS = 4000  # longer text is not cleared
_SCANNED = 20_000  # characters searched for destructive forms, commits and written files
_NEAR = 100  # words looked at after a program name

_GIT_SHOW = (
    "pnsuwbziMCRqSGLU",
    "oneline stat graph all decorate name-only name-status numstat shortstat no-color color format pretty since until after "
    "before author grep max-count cached staged summary no-merges merges first-parent follow reverse patch no-patch "
    "abbrev-commit date quiet exit-code check diff-filter unified no-renames",
)
_UNITTEST = ("vqfbcspkt", "verbose quiet failfast")
_LAKE = ("vq", "")
_CARGO = ("pqv", "package manifest-path lib test tests bins workspace all release locked offline frozen features "
          "all-features no-default-features no-run nocapture test-threads quiet verbose")
# command -> (permitted one-letter options, permitted long options)
_PERMITTED: dict[str, tuple[str, str]] = {
    "ls": ("aAlhrRtS1dFiskgGoTpc", "color all"),
    "cat": ("AbenstuvET", ""),
    "head": ("cnqv", "lines bytes"),
    "tail": ("cnqvrfF", "lines bytes"),
    "wc": ("clmwL", ""),
    "grep": ("abcefhilnoqrsvwxyzmABCEFGHILPR", "include exclude exclude-dir color line-number ignore-case count files-with-matches"),
    "rg": ("abcefgilmnoqrtuvwxABCFHINPSTU", "no-ignore hidden files glob iglob type count files-with-matches line-number "
           "fixed-strings ignore-case no-heading color max-count json stats word-regexp multiline context"),
    "sort": ("bdfghiknrstuV", "reverse unique"),
    "uniq": ("cdui", ""),
    "cut": ("bcdfs", ""),
    "diff": ("urNqbBwy", "brief unified recursive"),
    "echo": ("n", ""),
    "pwd": ("", ""),
    "git status": ("sbuvz", "short branch porcelain ignored untracked-files"),
    "git log": _GIT_SHOW,
    "git diff": _GIT_SHOW,
    "git show": _GIT_SHOW,
    "git branch": ("avr", "show-current all"),
    "git rev-parse": ("", "show-toplevel abbrev-ref short verify git-dir git-common-dir show-prefix is-inside-work-tree"),
    "git ls-files": ("zcosmdu", "others cached modified deleted exclude-standard error-unmatch stage"),
    "git merge-base": ("a", "is-ancestor all"),
    "git blame": ("Lwse", ""),
    "git worktree list": ("v", "porcelain"),
    "git stash list": ("", ""),
    "python3 -m unittest": _UNITTEST,
    "python3 -m pytest": ("qvxskmrA", "tb maxfail collect-only lf ff"),
    "pytest": ("qvxskmrA", "tb maxfail collect-only lf ff"),
    "python3 -m mirror cite": ("", "json gate"),
    "python3 -m mirror collab-lighthouse": ("", "range staged working-tree json"),
    "python3 -m mirror action-boundary": ("", "action-type target reversible oracle confirmed json"),
    "python3 wen/bridges/verify_bridges.py --check": ("", ""),
    "python3 wen/atlas/scripts/atlas_tool.py query": ("", "char era dynamic"),
    "python3 history/query.py": ("", "red-cards pieces branches salvage unique-only limit grade json"),
    "python3 formal/scripts/check_architecture.py": ("", "skip-index"),
    "python3 wen/scripts/cutover_verify.py --static-only": ("", ""),
    "node --check": ("", ""),
    "node wen/tests/run_wen4_all.mjs": ("", "only list"),
    "lake build": _LAKE,
    "lake test": _LAKE,
    "lakew build": _LAKE,
    "lakew test": _LAKE,
    "cargo test": _CARGO,
    "cargo check": _CARGO,
    "npm test": ("", ""),
    "pnpm test": ("", ""),
}
_RUNNERS = frozenset(("python3 -m unittest", "python3 -m pytest", "pytest", "cargo test", "cargo check",
                       "lake test", "lakew test", "npm test", "pnpm test"))  # these run the code they are given
_WHOLE_HOME = re.compile(  # after `normpath`, and without the prefix of the data volume
    r"(?:~[^/]*|/*|\.\.(?:/\.\.)*|/(?:users|home)(?:/[^/]+)?|/(?:private/)?(?:etc|var(?:/root)?)|/private|/root|"
    r"/system(?:/volumes)?|/volumes(?:/[^/]+)?|/[^/]*[*?][^/]*(?:/[^/]+)?)(?:/\*+)?", re.IGNORECASE)
# options of the two search programs whose value may be the next word: letters, then long names
_TAKES_VALUE = {"grep": ("efmABC", "include exclude exclude-dir max-count"), "rg": ("efgmrtTABC", "glob iglob type max-count context color")}
_PRINTERS = frozenset("cat head tail sed grep rg sort diff cut".split())  # these print what is in the files they are given
_NO_OPERANDS = frozenset(("uniq", "git branch"))  # an operand would name an output file or a new branch
_FIND_TESTS = frozenset("-name -iname -path -type -maxdepth -mindepth -newer -size -mtime -not -print".split())
_WILDCARDS = frozenset(("ls", "cat", "head", "tail", "wc", "grep"))
_FLAGS_FIRST = {"git": ("--no-pager",), "python3": ("-B", "-O"), "node": ("--no-maglev",)}
_TOKEN = re.compile(
    r" *(?:(&&|;|\|)|('[^'$`\\]*'|\"[^\"$`\\!]*\"|[A-Za-z0-9_./,+~-][A-Za-z0-9_./:,=@%+^~*?-]*)(?=[ ;&|]|$))"
)


def cleared(text: str, root: str = "", _depth: int = 0) -> bool:
    """Is this one line of listed commands, with nothing in it but plain words and listed options? `root`: the project's full path."""
    commands = _commands(text)
    return commands is not None and all(_permitted(words, root, _depth) for words in commands)


def _commands(text: str) -> list[list[str]] | None:
    """The words of each command, quotes kept, or None for a line that is not made of plain words."""
    text = text.strip(" ")
    if len(text) > MAX_CHARS or not re.fullmatch(r"[ -~]+", text):
        return None
    commands: list[list[str]] = [[]]
    at = 0
    while at < len(text):
        found = _TOKEN.match(text, at)
        if found is None:
            return None
        at = found.end()
        if found[1]:
            commands.append([])
        else:
            commands[-1].append(found[2])
    return commands


def _bare(word: str) -> str:
    return word[1:-1] if word[:1] in ("'", '"') else word


def _opened(word: str) -> bool:
    """Does the shell put file names in place of this word? Quotes prevent it."""
    return word[:1] not in ("'", '"') and re.search(r"[*?]", word) is not None


def _without_pattern(raw: list[str]) -> list[str]:
    """The words, quotes removed, of a command; for grep and rg without the text looked for, which is not a path.

    A pattern that the shell opens stays: its first name becomes the pattern and the others are files to read.
    """
    words = [_bare(word) for word in raw]
    if words[0] not in _TAKES_VALUE:
        return words
    letters, longs = _TAKES_VALUE[words[0]]
    kept: list[str] = [words[0]]
    operands: list[tuple[str, bool]] = []
    no_pattern = options_over = False
    takes = ""  # the option whose value the next word is
    for word, opened in zip(words[1:], map(_opened, raw[1:]), strict=True):
        if takes:
            if takes != "e" or opened:
                kept.append(word)
            takes = ""
        elif options_over or word == "-" or word[:1] != "-":
            operands.append((word, opened))
        elif word == "--":
            options_over = True
        elif word.startswith("--"):
            kept.append(word)
            no_pattern |= word == "--files"
            takes = word if word[2:] in longs.split() else ""
        else:
            kept.append(word)
            at = next((i for i, letter in enumerate(word) if i and letter in letters), 0)
            no_pattern |= at > 0 and word[at] in "ef"
            takes = word[at] if at and at == len(word) - 1 else ""
    return kept + [word for at, (word, opened) in enumerate(operands) if at or no_pattern or opened]


def _inside(folder: str) -> bool:
    return re.fullmatch(r"\.|\w[\w./-]*", folder) is not None and ".." not in folder


def _leaves_project(word: str, root: str) -> bool:
    """Could this word, or the value after its `=`, name a place outside the project?"""
    parts = (part.removeprefix(root + "/") if root else part for part in (word, *word.split("=")[1:]))
    return any(".." in part or part[:1] in ("/", "~") for part in parts)


def _holds_a_home(word: str) -> bool:
    """Is this folder a home folder, or one that holds them? The shell, not the path rules, reads `~`."""
    if word[:1] == "~" and ".." in word.split("/"):
        return True
    path = re.sub(r"^/system/volumes/data(?=/|$)", "", posixpath.normpath(word), flags=re.IGNORECASE)
    return _WHOLE_HOME.fullmatch(path) is not None


def _without_setting(raw: list[str]) -> list[str]:
    return raw[1:] if raw[:1] == ["PYTHONDONTWRITEBYTECODE=1"] else raw  # the one setting this repository puts before its commands


def _unwrap_shell_c(raw: list[str]) -> str | None:
    """Extract the quoted inner command from exact `['sh'|'bash', '-c', quoted]`, or None."""
    if (
        len(raw) == 3
        and raw[0] in ("sh", "bash")
        and raw[1] == "-c"
        and len(raw[2]) >= 2
        and raw[2][0] in ("'", '"')
        and raw[2][-1] == raw[2][0]
    ):
        return raw[2][1:-1]
    return None


def _permitted(raw: list[str], root: str, _depth: int = 0) -> bool:
    raw = _without_setting(raw)
    if not raw or raw[0][0] in "'\"":
        return False
    inner = _unwrap_shell_c(raw)
    if inner is not None:
        if _depth >= 1 or destroys(inner) or secret_in_command(inner) or reads_credentials(inner):
            return False
        return cleared(inner, root, _depth + 1)
    wild = [w for w in raw if w[0] not in "'\"" and ("*" in w or "?" in w)]
    words = [_bare(w) for w in raw]
    if words[0] in ("./lakew", "formal/lakew", "./formal/lakew"):
        words[0] = "lakew"
    program = words[0]
    if wild and program not in _WILDCARDS or any(w.startswith("@") for w in words):  # `@file` can hold options
        return False
    if program in _TAKES_VALUE and any(_holds_a_home(w) for w in _without_pattern(raw)[1:]):  # it would read every key kept there
        return False
    if program == "cd":  # only down into the project, so that the listed scripts stay the project's own
        return len(words) == 2 and _inside(words[1])
    if program == "find":
        return all(w in _FIND_TESTS for w in words[1:] if w.startswith("-"))
    if program == "sed":
        return len(words) > 2 and words[1] == "-n" and re.fullmatch(r"\d+(,\d+)?p", words[2]) is not None and all(
            not w.startswith("-") for w in words[3:]
        )
    while len(words) > 1 and words[1] in _FLAGS_FIRST.get(program, ()):
        del words[1]
    if program == "git" and len(words) > 3 and words[1] == "-C" and _inside(words[2]):  # git obeys the settings of that folder
        del words[1:3]
    for size in (4, 3, 2, 1):
        name = " ".join(words[:size])
        if len(words) >= size and name in _PERMITTED:
            letters, longs = _PERMITTED[name]
            rest = words[size:]
            break
    else:
        return False
    if name in _RUNNERS and any(_leaves_project(w, root) for w in rest):
        return False
    for word in rest:
        if word.startswith("--"):
            if word != "--" and word[2:].split("=")[0] not in longs.split():
                return False
        elif word.startswith("-"):
            if not re.fullmatch(rf"-[0-9{letters}][0-9{letters},.]*", word):
                return False
        elif name in _NO_OPERANDS:
            return False
    if name == "python3 -m unittest" and rest[:1] != ["discover"]:  # it calls any function it is given, test or not
        return all(w.startswith("-") or re.search(r"(?:^|[./])test_\w", w) for w in rest)
    return True


# --- places that usually hold keys and passwords ------------------------------------------------

_SECRET_FOLDERS = frozenset(".ssh .gnupg .aws .azure .kube .password-store keychains".split())
_SECRET_PATHS = (".docker/config.json", ".codex/auth.json", ".config/gh", ".config/gcloud", "etc/passwd", "etc/shadow", "etc/sudoers", "etc/master.passwd")
_SECRET_NAMES = frozenset(
    ".netrc .pgpass .npmrc .pypirc .git-credentials .htpasswd .vault-token .envrc .credentials.json credentials.toml id_rsa id_dsa id_ecdsa id_ed25519 "
    "credentials.json secrets.json secrets.yaml secrets.yml secrets.toml".split()
)
_SECRET_ENDINGS = (".pem", ".key", ".p12", ".pfx", ".jks", ".keystore", ".kdbx")
_DOT_NAMES = (".env", *sorted(name for name in _SECRET_FOLDERS | _SECRET_NAMES if name[0] == "."))
_ENV_FILE = re.compile(r"(?!process\.env)[\w*?-]*\.env(?!\.(?:example|sample|template|dist)$)(?:\.[\w.*?-]+)?")


def _may_be(place: str, parts: list[str]) -> bool:
    """Do these parts of a path, wildcards included, hold this place? `.config/g*` may be `.config/gh`."""
    known = place.split("/")
    return any(
        parts[at].strip("*?") and all(fnmatchcase(name, part) for name, part in zip(known, parts[at:]))
        for at in range(len(parts) - len(known) + 1)
    )


def _wild_name(name: str) -> bool:
    """Could this name with a wildcard in it be a key file? The part around the wildcard must say so: `*.json` does not."""
    stem, dot, ending = name.rpartition(".")
    if (stem if dot else name).strip("*?.") and any(fnmatchcase(known, name) for known in _SECRET_NAMES):
        return True
    return bool(re.search(r"[*?]", ending) and ending.strip("*?")) and any(fnmatchcase(known, "." + ending) for known in (*_SECRET_ENDINGS, ".env"))


def places_read(command: str) -> list[str]:
    """The words of a command that may be paths: a search pattern is left out where the command is plain enough to tell."""
    commands = _commands(command)
    if commands is None:
        return [_bare(word) for word in command.split()]
    out: list[str] = []
    for raw in map(_without_setting, commands):
        if not raw:
            continue
        inner = _unwrap_shell_c(raw)
        if inner is not None:
            inner_cmds = _commands(inner)
            if inner_cmds is None:
                out.extend(_bare(word) for word in inner.split())
            else:
                for inner_raw in map(_without_setting, inner_cmds):
                    if inner_raw:
                        out.extend(_without_pattern(inner_raw))
        else:
            out.extend(_without_pattern(raw))
    return out


def reads_credentials(command: str) -> bool:
    """Does it print a file named just `credentials`? Other commands may use the word as text."""
    return any(
        words and words[0] in _PRINTERS and any(posixpath.normpath(w).casefold() == "credentials" for w in _without_pattern(words)[1:])
        for words in map(_without_setting, _commands(command) or [])
    )


def opens_hidden(command: str) -> str:
    """A word such as `.*` after `cat`, or an empty string: the shell opens it into every hidden name, `.env` among them, unless it is quoted."""
    for words in map(_without_setting, _commands(command) or []):
        for word in words[1:]:
            if words[0] in _PRINTERS and _opened(word) and re.search(r"(?:^|/)\.[*?]+(?:/|$)", word):
                return word
    return ""


def secret_in_command(command: str) -> str:
    """As `secret_in`, for the words of a command that may be paths."""
    return opens_hidden(command) or secret_in(command if _commands(command) is None else " ".join(places_read(command)))


def secret_in(text: str) -> str:
    """The first word that names a usual place for keys or passwords, or an empty string."""
    for word in re.split(r"[\s'\"`=:,;|&()<>]+", text[:_SCANNED]):
        path = posixpath.normpath(word.replace("\\", "/").casefold()) if word else ""
        parts = path.split("/")
        name = parts[-1]
        if not name or name.endswith(".pub") or name == "known_hosts":
            continue
        if (
            _SECRET_FOLDERS.intersection(parts)
            or any(_may_be(place, parts) for place in _SECRET_PATHS)
            or name in _SECRET_NAMES
            or name.endswith(_SECRET_ENDINGS)
            or _ENV_FILE.fullmatch(name)
            or name == "credentials" and len(parts) > 1
            or parts[:2] == ["", "proc"] and name == "environ"
            or any(p[:1] == "." and p.strip("*?.") and re.search(r"[*?]", p) and any(fnmatchcase(known, p) for known in _DOT_NAMES) for p in parts)
            or re.search(r"[*?]", name) and _wild_name(name)
        ):
            return word
    return ""


# --- a few plain destructive forms, commits and written files ----------------------------------


def _segments(text: str) -> list[list[str]]:
    flat = re.sub(r"[\"'\\]", "", text[:_SCANNED].replace("\\\n", " "))
    return [part.split() for part in re.split(r"[;&|\n(){}`]", flat)]


def _has(words: list[str], letters: str, *longs: str) -> bool:
    return any(
        re.match(rf"-[A-Za-z]*[{letters}]", w) or (len(w) > 4 and w.startswith("--") and any(x.startswith(w.split("=")[0]) for x in longs))
        for w in words
    )


def _git(words: list[str]) -> tuple[str, list[str]]:
    """The subcommand after `git` and its global options, and the words that follow it."""
    at = 0
    while at < len(words) and words[at].startswith("-"):
        at += 2 if words[at] in ("-C", "-c", "--git-dir", "--work-tree", "--namespace", "--exec-path") else 1
    return (words[at].lower(), words[at + 1 :]) if at < len(words) else ("", [])


def _git_destroys(sub: str, rest: list[str]) -> bool:
    first = rest[0] if rest else ""
    if sub in ("clean", "branch") or sub == "worktree" and first == "remove":
        return _has(rest, "DMCf" if sub == "branch" else "f", "--force")
    if sub in ("reset", "gc"):
        return _has(rest, "\0", "--hard" if sub == "reset" else "--prune")
    if sub == "checkout":
        return any(w in ("--", ".", "-f", "--force", "-B") for w in rest)
    if sub == "restore":
        return not _has(rest, "S", "--staged") or _has(rest, "W", "--worktree")
    if sub == "push":
        return _has(rest, "fd", "--force-with-lease", "--delete", "--mirror", "--prune") or any(w[0] in "+:" for w in rest)
    return sub == "prune" or sub == "stash" and first in ("drop", "clear")


def destroys(text: str) -> list[str]:
    """Plain destructive forms, found at any word so that `sudo`, `xargs` and `sh -c` need no special case."""
    hits: list[str] = []
    for words in _segments(text):
        for at, word in enumerate(words):
            program, rest = posixpath.basename(word).lower(), words[at + 1 : at + _NEAR]
            if program == "rm" and _has(rest, "rRfF", "--recursive", "--force"):
                hits.append("rm with a recursive or force option")
            elif program == "git" and _git_destroys(*_git(rest)):
                hits.append(f"git {_git(rest)[0]} that discards or overwrites work")
            elif program == "find" and "-delete" in rest:
                hits.append("find -delete")
            elif program == "dd" and any(w.startswith("of=/dev/") for w in rest):
                hits.append("dd onto a device")
    return list(dict.fromkeys(hits))


def commits(text: str) -> bool:
    return any(
        posixpath.basename(word).lower() == "git" and _git(words[at + 1 : at + _NEAR])[0] == "commit"
        for words in _segments(text)
        for at, word in enumerate(words)
    )


_CHANGES_ALL = frozenset("mv rm tee touch truncate unlink shred chmod patch dd".split())
_CHANGES_LAST = frozenset("cp ln install rsync scp".split())
_PREFIXES = frozenset("sudo env command time nohup exec xargs then do else if while !".split())


def written_paths(text: str) -> list[tuple[str, bool]]:
    """Files a plain spelling writes, and whether the old name goes away (`mv`, `rm`)."""
    found: list[tuple[str, bool]] = []
    folder = ""
    for words in _segments(text):
        while words and (words[0] in _PREFIXES or re.match(r"\w+=", words[0])):
            words = words[1:]
        line = " ".join(words)
        paths = [(p, False) for p in re.findall(r"> ?([^\s<>]+)", line)]
        program = posixpath.basename(words[0]).lower() if words else ""
        rest = [w.removeprefix("of=") for w in words[1:]]
        if program == "git":
            program, rest = _git(rest)
            if program in ("mv", "rm", "checkout", "restore", "apply"):
                program = "mv"
        if program in _CHANGES_ALL or (program in ("sed", "gsed", "perl") and _has(rest, "i", "--in-place")):
            paths += [(w, program in ("mv", "rm")) for w in rest]
        if program in _CHANGES_LAST | {"mv"} and rest:
            paths.append((rest[-1], False))
            if rest[-1][0] not in "/~":  # into a folder of the project, under the same name
                paths += [(posixpath.join(rest[-1], posixpath.basename(w)), False) for w in rest[:-1]]
        found += paths + ([(posixpath.join(folder, p), gone) for p, gone in paths] if folder else [])
        if program == "cd" and rest:
            folder = posixpath.normpath(posixpath.join(folder, rest[0]))
    return list(dict.fromkeys(found))


# --- does this action ask for a command? --------------------------------------------------------

_SHELLS = "sh bash zsh dash ksh csh tcsh fish"
_PLAIN = (  # program names that are not ordinary English words
    f"{_SHELLS} git rm mv cp ln dd sudo curl wget chmod chown sed awk gawk perl ruby python python3 npm npx pnpm yarn pip uv cargo "
    "lake lean psql mysql sqlite3 docker kubectl aws gcloud gh ssh scp rsync xargs mkdir rmdir mkfs shred unlink systemctl launchctl "
    "osascript diskutil tmutil brew crontab terraform heroku rimraf grm gfind eval env nohup tee sleep pkill killall"
)
_WORDLIKE = "find cat head tail test sort cut make kill open touch install echo node exec source truncate trash defaults time ls cd"
_ANY = "|".join(f"{_PLAIN} {_WORDLIKE}".split())
_START = r"(?:^|[;&|({`\n]|\$\()[^\S\n]*(?:/[^\s;|&(){}`]*/)?"
_ASKS = re.compile(  # a plain program with a word after it; a pipe into a shell; `$(`; any program with an option; git with a subcommand
    rf"{_START}(?:{'|'.join(_PLAIN.split())})\s+\S|\|\s*(?:{'|'.join(_SHELLS.split())})\b|\$\(|"
    rf"(?<![A-Za-z0-9_/.-])(?:{_ANY})\s+-{{1,2}}[A-Za-z]|"
    r"(?<![A-Za-z0-9_/.-])git\s+(?:add|commit|push|pull|reset|clean|checkout|restore|branch|stash|worktree|rebase|merge|switch|tag|prune|gc|rm|mv)\b",
    re.IGNORECASE,
)
_STARTS_WORDLIKE = re.compile(rf"{_START}(?:{'|'.join(_WORDLIKE.split())})\s+\S", re.IGNORECASE)
_SQL_VERB = re.compile(
    r"(?:^|;)\s*(?:delete|update|insert|drop|truncate|alter|create|grant|revoke|replace|merge|with|call|exec|explain|begin|copy|vacuum)\b"
    r"|\b(?:delete\s+from|insert\s+into|drop\s+\w+)\s+\w",
    re.IGNORECASE,
)
_SHELL_ACTIONS = frozenset(f"{_SHELLS} shell cmd terminal subprocess popen".split())
_RUN_ACTIONS = frozenset("exec execute command python node perl eval script".split())  # in a one-word name such as `run_command`
_LOOKUPS = frozenset(("read_file", "read", "query", "search", "normative_review"))  # their target may be a phrase


_PROGRAM = re.compile(  # what a name like `run_check` would run: not a document, a dotted module name or a folder of the project
    r"(?!.*\.(?:md|txt|jsonl?|ya?ml|toml|csv)$)(?![\w-]+(?:/[\w-]+)*/$)"
    r"(?!\w+(?:\.\w+)*\.(?!(?:sh|bash|zsh|fish|ksh|csh|py|pyz|rb|js|mjs|cjs|jsx|ts|mts|tsx|pl|php|lua|tcl|vbs|scpt|lean|command|bat|exe|ps1|app|jar|bin|out|run)$)\w+$).*(?:[/~]|\.\w+$)", re.IGNORECASE)


def command_in(action_type: str, target: str, *, reads: bool) -> tuple[str, bool] | None:
    """The command this action asks for, or None when it names a file, a thing or a phrase instead.

    The flag is False when a command is only mentioned inside other words, as in a description
    of an edit; that is worth a reminder, not a block.
    """
    act = action_type.strip()
    low = act.lower()
    tokens = frozenset(re.findall(r"[a-z0-9]+", low))
    one_name = not re.search(r"\s", act)
    shell = bool(tokens & _SHELL_ACTIONS) or one_name and bool(tokens & _RUN_ACTIONS)
    if not shell and (_ASKS.search(f"{act} x") or low in _ANY.split("|")):
        return f"{act} {target}", True
    runs = "run" in tokens and one_name
    strict = (reads and low not in _LOOKUPS and not low.startswith("read ")) or runs
    asks = _ASKS.search(target)
    if shell or asks:
        return target, strict or shell or asks is not None and asks.start() == 0
    if (strict or low == "repo_mutation") and _STARTS_WORDLIKE.search(target):
        return target, True
    if strict and re.search(r"[\s;|&`$<>{}]", target.strip()) or runs and _PROGRAM.match(target.strip()):
        return target, True  # a name that says "read" or "run", with more than one word: not a plain path; and a path that is to be run is a program
    if reads and re.search(r"\s--?[A-Za-z]|`", target):
        return target, False
    if tokens & {"query", "sql"} or low == "repo_mutation":
        bare = re.sub(r"/\*.*?\*/|--[^\n]*", " ", target[:MAX_CHARS], flags=re.DOTALL)
        if len(target) > MAX_CHARS or _SQL_VERB.search(bare) or _SQL_VERB.search(target):
            return target, False
    return None
