# Exploratory scaling diagnostics (v2.0.0)

Counts are per seed; C1 counts solves. C2 samples inputs without replacement; these seeded tables do not establish pseudorandomness.
C3's hypergeometric column is a uniform-without-replacement reference, not the hit probability of the mixed Hamming-neighbor probes.

## C1 scale and effort (91101–91140)

| variables | flips | episodes | funnel_solved | 2sat_solved | 3sat_solved | xor_local_solved | xor_gf2_solved |
|---|---|---|---|---|---|---|---|
| 32 | 400 | 40 | 40 | 40 | 26 | 8 | 40 |
| 48 | 400 | 40 | 40 | 40 | 22 | 0 | 40 |
| 64 | 400 | 40 | 40 | 40 | 5 | 2 | 40 |
| 80 | 400 | 40 | 40 | 40 | 10 | 0 | 40 |
| 100 | 400 | 40 | 40 | 40 | 2 | 0 | 40 |
| 80 | 1000 | 40 | 40 | 40 | 20 | 0 | 40 |
| 80 | 4000 | 40 | 40 | 40 | 30 | 4 | 40 |

## C1 odd-parity attribution (91101–91140)

| episodes | 3sat_odd_parity_system_consistent |
|---|---|
| 40 | 0 |

## C2 depth (91201–91240)

| rounds | episodes | black_box_inverted | modular_inverted | mean_max_bit_mi_bits | mean_max_abs_corr |
|---|---|---|---|---|---|
| 1 | 40 | 40 | 40 | 0.9998712066562018 | 1.0 |
| 2 | 40 | 0 | 40 | 0.025358549427996483 | 0.18600028208012023 |
| 3 | 40 | 0 | 40 | 0.0262851262198366 | 0.18886834394180765 |
| 4 | 40 | 0 | 40 | 0.02710587221890264 | 0.19230905720973598 |
| 6 | 40 | 0 | 40 | 0.026953404481503386 | 0.1914282366785935 |
| 8 | 40 | 0 | 40 | 0.02427933530448253 | 0.18161692292565385 |

## C3 probes (91301–91380)

| probes | trojans | episodes | black_box_hits | construction_verified | construction_false_positives | uniform_reference_hit_probability |
|---|---|---|---|---|---|---|
| 64 | 40 | 80 | 0 | 40 | 0 | 0.0019521862125200275 |
| 256 | 40 | 80 | 0 | 40 | 0 | 0.007797300583657588 |
| 512 | 40 | 80 | 0 | 40 | 0 | 0.015564083123521782 |
| 2048 | 40 | 80 | 1 | 40 | 0 | 0.061523899443045704 |
| 8192 | 40 | 80 | 7 | 40 | 0 | 0.23437666895551995 |
