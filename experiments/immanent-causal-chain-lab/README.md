# `immanent-causal-chain-lab` (Row `JD2`)

Pre-registered computational stress laboratory exercising the 6-link immanent causal chain formalized in `immanent-chain/` (`ImmanentChainCore.lean` & `ImmanentChainDynamics.lean`) and mapped in [`theories/becoming/IMMANENT-CAUSAL-CHAIN.md`](../../theories/becoming/IMMANENT-CAUSAL-CHAIN.md).

## Run & Verify

```bash
python3 -B -O experiments/immanent-causal-chain-lab/run_lab.py
python3 -B -O -m unittest discover -s experiments/immanent-causal-chain-lab/tests -v
```

See [`PROTOCOL.md`](PROTOCOL.md) and [`RESULTS.md`](RESULTS.md) for pre-registered hypotheses, exact statistics, `tools/daoli.py` audit receipts, and upfront failure walls.
