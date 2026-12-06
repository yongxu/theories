# Ren: Portable Multi-Agent Engineering Upgrade Kit (BO8, 6 December 2026)

*Recorded from the conversation on 6 December 2026.*

> 请思考一下 - 我们能不能做一个“工程升级包”给在其他project协作的agents，然后他们也可以把他们的项目变得同样smooth - 可以是一个文件，也可以是一个folder - 如果需要，还可以包含一些可运行工具

> 方案 B：先放在 theories 仓库里的一个独立子目录，后面需要再单独拆出来。
>
> 先不用试其他项目，先做出来再说

Context: Implementing Row `BO8` (`tools/agent-collab-kit/`) as a self-contained, zero-dependency multi-agent engineering upgrade kit (stdlib Python `-B -O` CLIs `doctor.py`, `worktree.py`, `gate.py`, `train.py`, `bootstrap.py`, presets for fullstack-web / compiled-systems / python-ml-docs, `SKILL.md`, `PLAYBOOK.md`, `AGENTS-SNIPPET.md`, `README.md`, and temporary-repo unit tests) packaged in an independent directory of `theories` so it can be extracted cleanly into other repositories or global skill directories later. Strictly local per Rule 7 and strictly lossless per Rule 5.
