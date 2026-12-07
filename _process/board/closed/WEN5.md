---
item: WEN5
order: 274
---
| **WEN5: 地图原生单序无标古典「文」重构（`daoli-stage0` + `wen-stage2` 去 C 宽幅基型与假托硬件词、`一动` 无标展开、真布尔单字原语与诚实 WASM 底层分界）** | Landed in `HC-TRAIN-146` (**MILESTONE #150 Clean Train**, `8d96c9d72c`): lockstep Stage 0 (`daoli-stage0`) & Stage 2 (`wen-stage2`) Map-native, type-optional single-sorted unfolding (`一动`), subtracting C-style width types (`整`/`小整`/`列`/`闭函`) & hardware-in-hanfu primitives, preserving erasure soundness (`K-ATK-14`, `@Prop` namespace & capture-avoiding `instantiate_proof`), porting canonical examples & offline IDE (`examples.mjs`, `index.html`, `test_wen4a_ide.mjs`), and passing `cargo test --workspace` (`245/245`), `run_all.mjs --tier inner` (`16/16`), `wen-stage2.wasm == wen-stage3.wasm` bit-exact (`112,967 B`, `0` imports), `test_wen4b_exec_classical` (`WEN5-1`..`WEN5-12`), `test_wen4a_ide`, `test_wen3_classical`, and `test_phase4b_proofs` directly on `main` with frozen `daoli_kernel_wasm.wasm` (`178,251 B`, `18a4c306...`) untouched. |
