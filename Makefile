.PHONY: research-check research-check-strict research-render research-render-indexes research-find research-test research-imports research-links research-secrets experiment-test artifacts-check lean-check lean-check-periphery lean-check-all lean-check-stale lean-lake-kernel lean-lake-build gate gate-plan gate-push train-status train-run train-dry-run train-watch-batch secrets-fast links-fast
export QUERY

lean-check:
	python3 -B tools/research/gate.py hold -- python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py

lean-check-periphery:
	python3 -B tools/research/gate.py hold -- python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --all

lean-check-all: lean-check lean-check-periphery

lean-check-stale:
	python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --check-stale

lean-lake-kernel:
	cd experiments/integrated-correction/general-framework/generative-basis/lean && lake build BecomingKernel

lean-lake-build:
	cd experiments/integrated-correction/general-framework/generative-basis/lean && lake build

research-check:
	python3 -B tools/research/research.py secrets
	python3 -B tools/research/research.py check

# CI: also fails when a render would change any generated page (the Lean catalogue included), and, through
# check --indexes, when the six directory indexes are behind.
research-check-strict:
	python3 -B tools/research/research.py secrets
	python3 -B tools/research/research.py check --strict-fresh
	python3 -B tools/research/research.py check --indexes

# The six directory indexes alone, in seconds: the integrator's batch runs it after its last merge of main (row NS).
research-render-indexes:
	python3 -B tools/research/research.py render --indexes

research-render:
	python3 -B tools/research/research.py render

research-find:
	python3 -B tools/research/research.py find

research-test:
	python3 -B -m unittest discover -s tools/research/tests -p 'test_*.py'

research-imports:
	python3 -B tools/research/research.py imports

research-links:
	python3 -B tools/research/research.py links

research-secrets:
	python3 -B tools/research/research.py secrets

experiment-test:
	python3 -B -O tools/research/run_experiment_tests.py

artifacts-check:
	python3 -B -O tools/research/research.py artifacts --staged

# A landing's gate: the checks its changed paths can reach, several at a time (JOBS=N, four by default), a pass kept
# per tree, heavy runs in the slots this repository's worktrees share (tools/research/gate.py). FULL=1 runs every
# check, reusing only passes on this same tree, at a phase's end and before a push; FRESH=1 with it reuses none.
gate:
	$(if $(JOBS),GATE_JOBS=$(JOBS) ,)python3 -B tools/research/gate.py run --base $(or $(BASE),main) $(if $(FULL),--full,) $(if $(FRESH),--fresh,)

gate-plan:
	python3 -B tools/research/gate.py plan --base $(or $(BASE),main)

# Before a push (Ren's): the full set, then the push screen from the remote's main (GATE_PUSH_ACK names binaries looked at).
gate-push:
	python3 -B tools/research/gate.py push --tip $(or $(TIP),HEAD)

# Automated dropbox merge-train & fast incremental checks (BO4)
train-status:
	python3 -B -O tools/research/merge_train.py status

train-run:
	python3 -B -O tools/research/merge_train.py run --from-queue --auto-render

train-dry-run:
	python3 -B -O tools/research/merge_train.py run --from-queue --include-board-waiting --dry-run

train-watch-batch:
	python3 -B -O tools/research/merge_train.py watch --batch-size 3 --batch-wait 120 --include-board-waiting

secrets-fast:
	python3 -B -O tools/research/research.py secrets --base $(or $(BASE),main)

links-fast:
	python3 -B -O tools/research/research.py links --base $(or $(BASE),main)
