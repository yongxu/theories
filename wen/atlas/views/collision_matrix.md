# Wen Atlas Collision & Stratification Matrix

## Summary

- `GREEN_ORTHOGONAL`: **698**
- `YELLOW_DIACHRONIC_OR_STRATUM`: **509**
- `RED_SAME_SLOT_COLLISION`: **6**
- Explicit `conflation_hazard` edges: **120**

## YELLOW: Diachronic / Stratum / Shift Pairs

| Glyph | Sense 1 | Sense 2 | Era / Stratum | Slots | Documented Via |
|---|---|---|---|---|---|
| 举 | `举@jǔ@H0` | `举@jǔ@H1` | H0/S1 → H1/S1 | intervention_op / obs_op | `shift_derives` |
| 举 | `举@jǔ@H0` | `举@jǔ@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to` |
| 举 | `举@jǔ@H1` | `举@jǔ@H2` | H1/S1 → H2/S2 | obs_op / intervention_op | `shift_derives` |
| 举 | `举@jǔ@H1` | `举@jǔ@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 义 | `义@yì@H1` | `义@yì@H2` | H1/S1 → H2/Fa | carrier / carrier | `stratum_split` |
| 于 | `于@yú@H1` | `于@yú@H4` | H1/S1 → H4/S2 | scope / scope | `evolves_to` |
| 亏 | `亏@kuī@H0` | `亏@kuī@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 亡 | `亡@wáng@H1` | `亡@wáng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 传 | `传@chuán@H0` | `传@chuán@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 传 | `传@chuán@H0` | `传@chuán@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 传 | `传@chuán@H1` | `传@chuán@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 传 | `传@zhuàn@H1` | `传@zhuàn@H2` | H1/S2 → H2/S2 | carrier / carrier | `evolves_to` |
| 余 | `余@yú@H0` | `余@yú@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 余 | `余@yú@H0` | `余@yú@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 余 | `余@yú@H1` | `余@yú@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 信 | `信@xìn@H0` | `信@xìn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 信 | `信@xìn@H0` | `信@xìn@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 信 | `信@xìn@H1` | `信@xìn@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 信 | `信@xìn@H2#1` | `信@xìn@H4` | H2/S2 → H4/S2 | carrier / carrier | `evolves_to` |
| 偏 | `偏@piān@H0` | `偏@piān@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 偏 | `偏@piān@H0` | `偏@piān@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 偏 | `偏@piān@H1` | `偏@piān@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 储 | `储@chǔ@H1` | `储@chǔ@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 养 | `养@yǎng@H0` | `养@yǎng@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 养 | `养@yǎng@H0` | `养@yǎng@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to_path` |
| 养 | `养@yǎng@H0` | `养@yǎng@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 养 | `养@yǎng@H1` | `养@yǎng@H2` | H1/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to` |
| 养 | `养@yǎng@H1` | `养@yǎng@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 养 | `养@yǎng@H2` | `养@yǎng@H4` | H2/S2 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 决 | `决@jué@H0` | `决@jué@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 决 | `决@jué@H0` | `决@jué@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to` |
| 决 | `决@jué@H1` | `决@jué@H2` | H1/S1 → H2/S2 | intervention_op / intervention_op | `shift_derives` |
| 分 | `分@fēn@H0` | `分@fēn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 别 | `别@bié@H1` | `别@bié@H1#2` | H1/S1 → H1/S1 | obs_op / intervention_op | `shift_derives` |
| 别 | `别@bié@H1` | `别@bié@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 刹 | `刹@chà@H2` | `刹@chà@H4` | H2/S3 → H4/S2 | scale / scale | `evolves_to` |
| 动 | `动@dòng@H0` | `动@dòng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 动 | `动@dòng@H0` | `动@dòng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 动 | `动@dòng@H1` | `动@dòng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 动 | `动@dòng@H1` | `动@dòng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 势 | `势@shì@H0` | `势@shì@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 势 | `势@shì@H0` | `势@shì@H2` | H0/S1 → H2/S3 | carrier / carrier | `stratum_split` |
| 势 | `势@shì@H1` | `势@shì@H2` | H1/S1 → H2/S3 | carrier / carrier | `conflation_hazard` |
| 化 | `化@huà@H0` | `化@huà@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 化 | `化@huà@H0` | `化@huà@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 化 | `化@huà@H1` | `化@huà@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 化 | `化@huà@H1` | `化@huà@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 升 | `升@shēng@H1#1` | `升@shēng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 升 | `升@shēng@H1#1` | `升@shēng@H2` | H1/S1 → H2/S3 | step_op / step_op | `stratum_split` |
| 升 | `升@shēng@H1#1` | `升@shēng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 升 | `升@shēng@H2` | `升@shēng@H4` | H2/S3 → H4/S1 | step_op / step_op | `stratum_split` |
| 危 | `危@wēi@H0` | `危@wēi@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 危 | `危@wēi@H0` | `危@wēi@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 危 | `危@wēi@H1` | `危@wēi@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 历 | `历@lì@H0` | `历@lì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 历 | `历@lì@H1#2` | `历@lì@H2` | H1/S2 → H2/S2 | scale / scale | `evolves_to` |
| 压 | `压@yā@H0` | `压@yā@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 及 | `及@jí@H0` | `及@jí@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 变 | `变@biàn@H0` | `变@biàn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 变 | `变@biàn@H0` | `变@biàn@H2` | H0/S1 → H2/S2 | step_op / step_op | `evolves_to_path` |
| 变 | `变@biàn@H0` | `变@biàn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 变 | `变@biàn@H1` | `变@biàn@H2` | H1/S1 → H2/S2 | step_op / step_op | `evolves_to` |
| 变 | `变@biàn@H1` | `变@biàn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 变 | `变@biàn@H2` | `变@biàn@H4` | H2/S2 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 叠 | `叠@dié@H0` | `叠@dié@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 叠 | `叠@dié@H0` | `叠@dié@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 叠 | `叠@dié@H1` | `叠@dié@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 可 | `可@kě@H1` | `可@kě@H2` | H1/S1 → H2/S2 | modal / modal | `stratum_split` |
| 合 | `合@hé@H0` | `合@hé@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 合 | `合@hé@H0` | `合@hé@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 合 | `合@hé@H1` | `合@hé@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 同 | `同@tóng@H0` | `同@tóng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 同 | `同@tóng@H0` | `同@tóng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 同 | `同@tóng@H1` | `同@tóng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 和 | `和@hé@H0` | `和@hé@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 和 | `和@hé@H0` | `和@hé@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 和 | `和@hé@H0` | `和@hé@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 和 | `和@hé@H1` | `和@hé@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 和 | `和@hé@H1` | `和@hé@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 和 | `和@hé@H3` | `和@hé@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 唯 | `唯@wéi@H1` | `唯@wéi@H2` | H1/S1 → H2/S2 | scope / scope | `evolves_to` |
| 商 | `商@shāng@H0` | `商@shāng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 商 | `商@shāng@H0` | `商@shāng@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 商 | `商@shāng@H1` | `商@shāng@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 噪 | `噪@zào@H0` | `噪@zào@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 塞 | `塞@sè@H0` | `塞@sè@H1#2` | H0/S1 → H1/S1 | intervention_op / intervention_op | `shift_derives` |
| 塞 | `塞@sè@H1#1` | `塞@sè@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 境 | `境@jìng@H1` | `境@jìng@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
| 处 | `处@chù@H1` | `处@chù@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 复 | `复@fù@H0` | `复@fù@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 复 | `复@fù@H0` | `复@fù@H2` | H0/S1 → H2/S2 | step_op / step_op | `evolves_to_path` |
| 复 | `复@fù@H0` | `复@fù@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 复 | `复@fù@H1` | `复@fù@H2` | H1/S1 → H2/S2 | step_op / step_op | `evolves_to` |
| 复 | `复@fù@H1` | `复@fù@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 复 | `复@fù@H2` | `复@fù@H4` | H2/S2 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 好 | `好@hǎo@H0` | `好@hǎo@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 好 | `好@hǎo@H0` | `好@hǎo@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 好 | `好@hǎo@H1` | `好@hǎo@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 妄 | `妄@wàng@H0` | `妄@wàng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 妄 | `妄@wàng@H0` | `妄@wàng@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 妄 | `妄@wàng@H0` | `妄@wàng@H4` | H0/S1 → H4/S2 | pred / pred | `evolves_to_path` |
| 妄 | `妄@wàng@H1` | `妄@wàng@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 妄 | `妄@wàng@H1` | `妄@wàng@H4` | H1/S1 → H4/S2 | pred / pred | `evolves_to` |
| 妄 | `妄@wàng@H2` | `妄@wàng@H4` | H2/S3 → H4/S2 | pred / pred | `conflation_hazard` |
| 存 | `存@cún@H0` | `存@cún@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 存 | `存@cún@H0` | `存@cún@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 存 | `存@cún@H1` | `存@cún@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 存 | `存@cún@H1` | `存@cún@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 守 | `守@shǒu@H0` | `守@shǒu@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 守 | `守@shǒu@H0` | `守@shǒu@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 守 | `守@shǒu@H1` | `守@shǒu@H2` | H1/S1 → H2/S2 | intervention_op / carrier | `shift_derives` |
| 守 | `守@shǒu@H1` | `守@shǒu@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 安 | `安@ān@H0` | `安@ān@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 安 | `安@ān@H0` | `安@ān@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 安 | `安@ān@H1` | `安@ān@H1#2` | H1/S1 → H1/S2 | pred / obs_op | `shift_derives` |
| 安 | `安@ān@H1` | `安@ān@H1#3` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 安 | `安@ān@H1` | `安@ān@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 宜 | `宜@yí@H0` | `宜@yí@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 宜 | `宜@yí@H0` | `宜@yí@H2` | H0/S1 → H2/S2 | pred / pred | `evolves_to` |
| 宜 | `宜@yí@H1` | `宜@yí@H2` | H1/S1 → H2/S2 | pred / pred | `stratum_split` |
| 容 | `容@róng@H0` | `容@róng@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 容 | `容@róng@H0` | `容@róng@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 容 | `容@róng@H1` | `容@róng@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 察 | `察@chá@H0` | `察@chá@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 察 | `察@chá@H0` | `察@chá@H2` | H0/S1 → H2/S2 | obs_op / obs_op | `evolves_to_path` |
| 察 | `察@chá@H0` | `察@chá@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 察 | `察@chá@H1` | `察@chá@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `evolves_to` |
| 察 | `察@chá@H1` | `察@chá@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 察 | `察@chá@H2` | `察@chá@H4` | H2/S2 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 局 | `局@jú@H0` | `局@jú@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 局 | `局@jú@H0` | `局@jú@H4` | H0/S1 → H4/S1 | scope / scope | `conflation_hazard` |
| 局 | `局@jú@H1` | `局@jú@H4` | H1/S1 → H4/S1 | scope / scope | `conflation_hazard` |
| 展 | `展@zhǎn@H0` | `展@zhǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 展 | `展@zhǎn@H0` | `展@zhǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 展 | `展@zhǎn@H1` | `展@zhǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 屡 | `屡@lǚ@H1` | `屡@lǚ@H4` | H1/S1 → H4/S1 | modal / modal | `evolves_to` |
| 岁 | `岁@suì@H0` | `岁@suì@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 岁 | `岁@suì@H0` | `岁@suì@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 岁 | `岁@suì@H1` | `岁@suì@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 巨 | `巨@jù@H1` | `巨@jù@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 常 | `常@cháng@H0` | `常@cháng@H3` | H0/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 应 | `应@yìng@H0` | `应@yìng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 应 | `应@yìng@H0` | `应@yìng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 应 | `应@yìng@H1` | `应@yìng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 应 | `应@yīng@H2` | `应@yīng@H3` | H2/S3 → H3/S3 | modal / modal | `evolves_to` |
| 底 | `底@dǐ@H1` | `底@dǐ@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 度 | `度@dù@H0` | `度@dù@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 度 | `度@dù@H0` | `度@dù@H4` | H0/S1 → H4/S1 | scale / scale | `conflation_hazard` |
| 度 | `度@dù@H1` | `度@dù@H4` | H1/S1 → H4/S1 | scale / scale | `conflation_hazard` |
| 异 | `异@yì@H0` | `异@yì@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 异 | `异@yì@H0` | `异@yì@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 异 | `异@yì@H1` | `异@yì@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 归 | `归@guī@H0` | `归@guī@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 归 | `归@guī@H0` | `归@guī@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 归 | `归@guī@H1` | `归@guī@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 录 | `录@lù@H0` | `录@lù@H1` | H0/S1 → H1/S1 | carrier / obs_op | `shift_derives` |
| 录 | `录@lù@H0` | `录@lù@H2` | H0/S1 → H2/S2 | carrier / carrier | `evolves_to` |
| 录 | `录@lù@H0` | `录@lù@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 录 | `录@lù@H2` | `录@lù@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to` |
| 往 | `往@wǎng@H0` | `往@wǎng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 待 | `待@dài@H0` | `待@dài@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 待 | `待@dài@H0` | `待@dài@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 待 | `待@dài@H1` | `待@dài@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 律 | `律@lǜ@H1` | `律@lǜ@H2` | H1/S1 → H2/Fa | carrier / carrier | `stratum_split` |
| 律 | `律@lǜ@H1` | `律@lǜ@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 律 | `律@lǜ@H2` | `律@lǜ@H4` | H2/Fa → H4/S1 | carrier / carrier | `conflation_hazard` |
| 微 | `微@wēi@H0` | `微@wēi@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 必 | `必@bì@H1` | `必@bì@H2` | H1/S1 → H2/S2 | modal / modal | `conflation_hazard,stratum_split` |
| 恒 | `恒@héng@H0` | `恒@héng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 恒 | `恒@héng@H0` | `恒@héng@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 恒 | `恒@héng@H1` | `恒@héng@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 息 | `息@xī@H0` | `息@xī@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 息 | `息@xī@H0` | `息@xī@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 息 | `息@xī@H1` | `息@xī@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 恶 | `恶@è@H0` | `恶@è@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 恶 | `恶@è@H0` | `恶@è@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 恶 | `恶@è@H1` | `恶@è@H3` | H1/S1 → H3/S3 | pred / pred | `conflation_hazard,stratum_split` |
| 愿 | `愿@yuàn@H1` | `愿@yuàn@H2` | H1/S3 → H2/S3 | modal / modal | `evolves_to` |
| 成 | `成@chéng@H1` | `成@chéng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 截 | `截@jié@H0` | `截@jié@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 截 | `截@jié@H2` | `截@jié@H4` | H2/S1 → H4/S1 | scope / scope | `evolves_to` |
| 戾 | `戾@lì@H0` | `戾@lì@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 戾 | `戾@lì@H0` | `戾@lì@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 戾 | `戾@lì@H0` | `戾@lì@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 戾 | `戾@lì@H1` | `戾@lì@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 戾 | `戾@lì@H1` | `戾@lì@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 戾 | `戾@lì@H2` | `戾@lì@H4` | H2/S3 → H4/S1 | pred / pred | `stratum_split` |
| 承 | `承@chéng@H0` | `承@chéng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 承 | `承@chéng@H0` | `承@chéng@H3` | H0/S1 → H3/S3 | step_op / step_op | `stratum_split` |
| 承 | `承@chéng@H0` | `承@chéng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 承 | `承@chéng@H1` | `承@chéng@H3` | H1/S1 → H3/S3 | step_op / step_op | `stratum_split` |
| 承 | `承@chéng@H1` | `承@chéng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 承 | `承@chéng@H3` | `承@chéng@H4` | H3/S3 → H4/S1 | step_op / step_op | `conflation_hazard` |
| 护 | `护@hù@H0` | `护@hù@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 护 | `护@hù@H0` | `护@hù@H3` | H0/S1 → H3/S3 | intervention_op / intervention_op | `stratum_split` |
| 护 | `护@hù@H0` | `护@hù@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 护 | `护@hù@H1` | `护@hù@H3` | H1/S1 → H3/S3 | intervention_op / intervention_op | `stratum_split` |
| 护 | `护@hù@H1` | `护@hù@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 护 | `护@hù@H3` | `护@hù@H4` | H3/S3 → H4/S1 | intervention_op / intervention_op | `conflation_hazard` |
| 择 | `择@zé@H0` | `择@zé@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 择 | `择@zé@H0` | `择@zé@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 择 | `择@zé@H1` | `择@zé@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 损 | `损@sǔn@H0` | `损@sǔn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 探 | `探@tàn@H0` | `探@tàn@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 探 | `探@tàn@H0` | `探@tàn@H2` | H0/S1 → H2/S2 | obs_op / obs_op | `evolves_to_path` |
| 探 | `探@tàn@H0` | `探@tàn@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 探 | `探@tàn@H1` | `探@tàn@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `evolves_to` |
| 探 | `探@tàn@H1` | `探@tàn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 探 | `探@tàn@H2` | `探@tàn@H4` | H2/S2 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 推 | `推@tuī@H1` | `推@tuī@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 放 | `放@fàng@H0` | `放@fàng@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 散 | `散@sàn@H0` | `散@sàn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 散 | `散@sǎn@H1` | `散@sǎn@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 数 | `数@shù@H0` | `数@shù@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 数 | `数@shù@H0` | `数@shù@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 数 | `数@shù@H1` | `数@shù@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 施 | `施@shī@H0` | `施@shī@H1#1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 施 | `施@shī@H0` | `施@shī@H2` | H0/S1 → H2/S3 | step_op / step_op | `stratum_split` |
| 施 | `施@shī@H0` | `施@shī@H4` | H0/S1 → H4/S2 | step_op / step_op | `evolves_to_path` |
| 施 | `施@shī@H1#1` | `施@shī@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 施 | `施@shī@H1#1` | `施@shī@H2` | H1/S1 → H2/S3 | step_op / step_op | `stratum_split` |
| 施 | `施@shī@H1#1` | `施@shī@H4` | H1/S1 → H4/S2 | step_op / step_op | `evolves_to` |
| 施 | `施@shī@H2` | `施@shī@H4` | H2/S3 → H4/S2 | step_op / step_op | `stratum_split` |
| 既 | `既@jì@H0` | `既@jì@H1` | H0/S1 → H1/S1 | adverb / adverb | `evolves_to` |
| 时 | `时@shí@H0` | `时@shí@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 时 | `时@shí@H0` | `时@shí@H2` | H0/S1 → H2/S2 | scale / scale | `evolves_to_path` |
| 时 | `时@shí@H0` | `时@shí@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 时 | `时@shí@H1` | `时@shí@H2` | H1/S1 → H2/S2 | scale / scale | `evolves_to` |
| 时 | `时@shí@H1` | `时@shí@H4` | H1/S1 → H4/S1 | scale / scale | `conflation_hazard,evolves_to` |
| 时 | `时@shí@H2` | `时@shí@H4` | H2/S2 → H4/S1 | scale / scale | `evolves_to_path` |
| 明 | `明@míng@H0` | `明@míng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 明 | `明@míng@H0` | `明@míng@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 明 | `明@míng@H0` | `明@míng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 明 | `明@míng@H1` | `明@míng@H3` | H1/S1 → H3/S3 | pred / pred | `conflation_hazard,stratum_split` |
| 明 | `明@míng@H1` | `明@míng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 明 | `明@míng@H3` | `明@míng@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 易 | `易@yì@H0` | `易@yì@H1#1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 易 | `易@yì@H0` | `易@yì@H1#4` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 易 | `易@yì@H0` | `易@yì@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 易 | `易@yì@H1#1` | `易@yì@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 易 | `易@yì@H1#2` | `易@yì@H1#3` | H1/S1 → H1/S2 | pred / pred | `conflation_hazard` |
| 易 | `易@yì@H1#4` | `易@yì@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 映 | `映@yìng@H0` | `映@yìng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 映 | `映@yìng@H0` | `映@yìng@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 映 | `映@yìng@H1` | `映@yìng@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 显 | `显@xiǎn@H0` | `显@xiǎn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 显 | `显@xiǎn@H0` | `显@xiǎn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 显 | `显@xiǎn@H1` | `显@xiǎn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 显 | `显@xiǎn@H1` | `显@xiǎn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 期 | `期@qī@H0` | `期@qī@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 期 | `期@qī@H0` | `期@qī@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 期 | `期@qī@H1` | `期@qī@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 未 | `未@wèi@H0` | `未@wèi@H1` | H0/S1 → H1/S1 | adverb / adverb | `evolves_to` |
| 未 | `未@wèi@H0` | `未@wèi@H4` | H0/S1 → H4/S1 | adverb / adverb | `evolves_to_path` |
| 未 | `未@wèi@H1` | `未@wèi@H4` | H1/S1 → H4/S1 | adverb / adverb | `evolves_to` |
| 机 | `机@jī@H0` | `机@jī@H4#1` | H0/S1 → H4/S2 | carrier / carrier | `evolves_to` |
| 权 | `权@quán@H0` | `权@quán@H2` | H0/S1 → H2/S2 | carrier / carrier | `conflation_hazard` |
| 权 | `权@quán@H0` | `权@quán@H3` | H0/S1 → H3/S3 | carrier / carrier | `conflation_hazard` |
| 权 | `权@quán@H2` | `权@quán@H3` | H2/S2 → H3/S3 | carrier / carrier | `stratum_split` |
| 枢 | `枢@shū@H0` | `枢@shū@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 枢 | `枢@shū@H0` | `枢@shū@H2` | H0/S1 → H2/S2 | carrier / carrier | `stratum_split` |
| 枢 | `枢@shū@H0` | `枢@shū@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 枢 | `枢@shū@H1` | `枢@shū@H2` | H1/S1 → H2/S2 | carrier / carrier | `stratum_split` |
| 枢 | `枢@shū@H1` | `枢@shū@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 枢 | `枢@shū@H2` | `枢@shū@H4` | H2/S2 → H4/S1 | carrier / carrier | `stratum_split` |
| 格 | `格@gé@H0` | `格@gé@H4` | H0/S1 → H4/S1 | carrier / carrier | `conflation_hazard,evolves_to` |
| 格 | `格@gé@H2#1` | `格@gé@H3#1` | H2/S2 → H3/S3 | obs_op / obs_op | `conflation_hazard` |
| 欲 | `欲@yù@H0` | `欲@yù@H1` | H0/S3 → H1/S1 | modal / modal | `stratum_split` |
| 止 | `止@zhǐ@H0` | `止@zhǐ@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 止 | `止@zhǐ@H1` | `止@zhǐ@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 止 | `止@zhǐ@H1#2` | `止@zhǐ@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 步 | `步@bù@H0` | `步@bù@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 步 | `步@bù@H0` | `步@bù@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 步 | `步@bù@H1` | `步@bù@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 气 | `气@qì@H0` | `气@qì@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 气 | `气@qì@H2` | `气@qì@H3` | H2/S2 → H3/S3 | meta / meta | `stratum_split` |
| 治 | `治@zhì@H0` | `治@zhì@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 治 | `治@zhì@H0` | `治@zhì@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to_path` |
| 治 | `治@zhì@H0` | `治@zhì@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 治 | `治@zhì@H1` | `治@zhì@H2` | H1/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to` |
| 治 | `治@zhì@H1` | `治@zhì@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 治 | `治@zhì@H2` | `治@zhì@H4` | H2/S2 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 洽 | `洽@qià@H0` | `洽@qià@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 洽 | `洽@qià@H0` | `洽@qià@H2` | H0/S1 → H2/S2 | pred / pred | `stratum_split` |
| 洽 | `洽@qià@H0` | `洽@qià@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 洽 | `洽@qià@H1` | `洽@qià@H2` | H1/S1 → H2/S2 | pred / pred | `stratum_split` |
| 洽 | `洽@qià@H1` | `洽@qià@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 洽 | `洽@qià@H2` | `洽@qià@H4` | H2/S2 → H4/S1 | pred / pred | `stratum_split` |
| 混 | `混@hùn@H0` | `混@hùn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 混 | `混@hùn@H0` | `混@hùn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 混 | `混@hùn@H1` | `混@hùn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 漏 | `漏@lòu@H0` | `漏@lòu@H1` | H0/S1 → H1/S1 | step_op / pred | `shift_derives` |
| 漏 | `漏@lòu@H1` | `漏@lòu@H4` | H1/S1 → H4/S2 | pred / pred | `evolves_to` |
| 焦 | `焦@jiāo@H0` | `焦@jiāo@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 然 | `然@rán@H0` | `然@rán@H1#1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 然 | `然@rán@H0` | `然@rán@H1#2` | H0/S1 → H1/S1 | pred / connective | `shift_derives` |
| 照 | `照@zhào@H0` | `照@zhào@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 照 | `照@zhào@H0` | `照@zhào@H2` | H0/S1 → H2/S3 | obs_op / obs_op | `stratum_split` |
| 照 | `照@zhào@H0` | `照@zhào@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 照 | `照@zhào@H1` | `照@zhào@H2` | H1/S1 → H2/S3 | obs_op / obs_op | `conflation_hazard,stratum_split` |
| 照 | `照@zhào@H1` | `照@zhào@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 照 | `照@zhào@H2` | `照@zhào@H4` | H2/S3 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 状 | `状@zhuàng@H0` | `状@zhuàng@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 状 | `状@zhuàng@H0` | `状@zhuàng@H2` | H0/S1 → H2/S2 | carrier / carrier | `evolves_to_path` |
| 状 | `状@zhuàng@H0` | `状@zhuàng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 状 | `状@zhuàng@H1` | `状@zhuàng@H2` | H1/S1 → H2/S2 | carrier / carrier | `evolves_to` |
| 状 | `状@zhuàng@H1` | `状@zhuàng@H4` | H1/S1 → H4/S1 | carrier / carrier | `conflation_hazard,evolves_to` |
| 状 | `状@zhuàng@H2` | `状@zhuàng@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 独 | `独@dú@H0` | `独@dú@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 率 | `率@lǜ@H1` | `率@lǜ@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 环 | `环@huán@H0` | `环@huán@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 环 | `环@huán@H0` | `环@huán@H4#1` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 环 | `环@huán@H0` | `环@huán@H4#2` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 环 | `环@huán@H1` | `环@huán@H4#1` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 环 | `环@huán@H1` | `环@huán@H4#2` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 理 | `理@lǐ@H1` | `理@lǐ@H2` | H1/S1 → H2/S2 | carrier / carrier | `evolves_to` |
| 理 | `理@lǐ@H1` | `理@lǐ@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 理 | `理@lǐ@H2` | `理@lǐ@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 生 | `生@shēng@H0` | `生@shēng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 生 | `生@shēng@H0` | `生@shēng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 生 | `生@shēng@H1` | `生@shēng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 生 | `生@shēng@H1` | `生@shēng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 界 | `界@jiè@H0` | `界@jiè@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 界 | `界@jiè@H2` | `界@jiè@H3` | H2/U → H3/S3 | carrier / carrier | `stratum_split` |
| 益 | `益@yì@H0` | `益@yì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 盲 | `盲@máng@H0` | `盲@máng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 盲 | `盲@máng@H0` | `盲@máng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 盲 | `盲@máng@H1` | `盲@máng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 相 | `相@xiàng@H0` | `相@xiàng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 相 | `相@xiàng@H2` | `相@xiàng@H4` | H2/S3 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 破 | `破@pò@H0` | `破@pò@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 禁 | `禁@jìn@H0` | `禁@jìn@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 禁 | `禁@jìn@H0` | `禁@jìn@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 禁 | `禁@jìn@H1` | `禁@jìn@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 积 | `积@jī@H0` | `积@jī@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 称 | `称@chēng@H1` | `称@chēng@H4` | H1/S1 → H4/S1 | meta / meta | `evolves_to` |
| 移 | `移@yí@H0` | `移@yí@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 移 | `移@yí@H0` | `移@yí@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 移 | `移@yí@H1` | `移@yí@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 稳 | `稳@wěn@H0` | `稳@wěn@H1#1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 稳 | `稳@wěn@H0` | `稳@wěn@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 稳 | `稳@wěn@H0` | `稳@wěn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 稳 | `稳@wěn@H1#1` | `稳@wěn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 稳 | `稳@wěn@H1#1` | `稳@wěn@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 稳 | `稳@wěn@H1#1` | `稳@wěn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 稳 | `稳@wěn@H3` | `稳@wěn@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 竭 | `竭@jié@H1` | `竭@jié@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 竭 | `竭@jié@H1` | `竭@jié@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 类 | `类@lèi@H0` | `类@lèi@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 类 | `类@lèi@H0` | `类@lèi@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 类 | `类@lèi@H1` | `类@lèi@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 系 | `系@xì@H0` | `系@xì@H1` | H0/S1 → H1/S1 | connective / connective | `evolves_to` |
| 系 | `系@xì@H2` | `系@xì@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to` |
| 结 | `结@jié@H0` | `结@jié@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 绝 | `绝@jué@H0` | `绝@jué@H1#2` | H0/S1 → H1/S1 | intervention_op / intervention_op | `shift_derives` |
| 绝 | `绝@jué@H1#1` | `绝@jué@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 绝 | `绝@jué@H2` | `绝@jué@H4` | H2/U → H4/S2 | meta / meta | `conflation_hazard` |
| 继 | `继@jì@H0` | `继@jì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 继 | `继@jì@H0` | `继@jì@H2` | H0/S1 → H2/S2 | step_op / step_op | `evolves_to_path` |
| 继 | `继@jì@H1` | `继@jì@H2` | H1/S1 → H2/S2 | step_op / step_op | `evolves_to` |
| 维 | `维@wéi@H0` | `维@wéi@H3` | H0/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 缩 | `缩@suō@H0` | `缩@suō@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 缩 | `缩@suō@H1#1` | `缩@suō@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 耦 | `耦@ǒu@H0` | `耦@ǒu@H1` | H0/S1 → H1/S1 | connective / connective | `evolves_to` |
| 耦 | `耦@ǒu@H0` | `耦@ǒu@H4` | H0/S1 → H4/S1 | connective / connective | `evolves_to_path` |
| 耦 | `耦@ǒu@H1` | `耦@ǒu@H4` | H1/S1 → H4/S1 | connective / connective | `evolves_to` |
| 聚 | `聚@jù@H0` | `聚@jù@H1#1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 聚 | `聚@jù@H1#1` | `聚@jù@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 节 | `节@jié@H0` | `节@jié@H1#1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 节 | `节@jié@H0` | `节@jié@H4` | H0/S1 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 节 | `节@jié@H1#1` | `节@jié@H4` | H1/S1 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 若 | `若@ruò@H1#1` | `若@ruò@H1#2` | H1/S1 → H1/S2 | connective / connective | `conflation_hazard` |
| 藏 | `藏@zàng@H1` | `藏@zàng@H2` | H1/S1 → H2/S3 | carrier / carrier | `conflation_hazard,evolves_to` |
| 行 | `行@háng@H1` | `行@háng@H2` | H1/S1 → H2/S2 | carrier / carrier | `evolves_to` |
| 行 | `行@xíng@H1` | `行@xíng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 行 | `行@xíng@H1#2` | `行@xíng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 衡 | `衡@héng@H0` | `衡@héng@H2` | H0/S1 → H2/S2 | carrier / carrier | `evolves_to_path` |
| 补 | `补@bǔ@H0` | `补@bǔ@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 补 | `补@bǔ@H0` | `补@bǔ@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 补 | `补@bǔ@H1` | `补@bǔ@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 覆 | `覆@fù@H0` | `覆@fù@H1#1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 覆 | `覆@fù@H0` | `覆@fù@H1#2` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 覆 | `覆@fù@H0` | `覆@fù@H2` | H0/S1 → H2/S1 | step_op / step_op | `evolves_to_path` |
| 覆 | `覆@fù@H1#1` | `覆@fù@H2` | H1/S1 → H2/S1 | step_op / step_op | `evolves_to` |
| 覆 | `覆@fù@H1#2` | `覆@fù@H2` | H1/S1 → H2/S1 | step_op / step_op | `evolves_to_path` |
| 观 | `观@guàn@H1` | `观@guàn@H2` | H1/S2 → H2/S3 | carrier / carrier | `evolves_to` |
| 观 | `观@guān@H0` | `观@guān@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 观 | `观@guān@H0` | `观@guān@H2` | H0/S1 → H2/S3 | obs_op / obs_op | `stratum_split` |
| 观 | `观@guān@H0` | `观@guān@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 观 | `观@guān@H1` | `观@guān@H2` | H1/S1 → H2/S3 | obs_op / obs_op | `conflation_hazard,stratum_split` |
| 观 | `观@guān@H1` | `观@guān@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 观 | `观@guān@H2` | `观@guān@H4` | H2/S3 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 解 | `解@jiě@H0` | `解@jiě@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 解 | `解@jiě@H2#2` | `解@jiě@H4` | H2/U → H4/S1 | meta / meta | `conflation_hazard` |
| 警 | `警@jǐng@H0` | `警@jǐng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 警 | `警@jǐng@H0` | `警@jǐng@H4` | H0/S1 → H4/S2 | obs_op / obs_op | `evolves_to_path` |
| 警 | `警@jǐng@H1` | `警@jǐng@H4` | H1/S1 → H4/S2 | obs_op / obs_op | `evolves_to` |
| 证 | `证@zhèng@H0` | `证@zhèng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 证 | `证@zhèng@H0` | `证@zhèng@H2` | H0/S1 → H2/S3 | obs_op / obs_op | `stratum_split` |
| 证 | `证@zhèng@H0` | `证@zhèng@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 证 | `证@zhèng@H1` | `证@zhèng@H2` | H1/S1 → H2/S3 | obs_op / obs_op | `conflation_hazard,stratum_split` |
| 证 | `证@zhèng@H1` | `证@zhèng@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `conflation_hazard,evolves_to` |
| 证 | `证@zhèng@H2` | `证@zhèng@H4` | H2/S3 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 读 | `读@dú@H0` | `读@dú@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 读 | `读@dú@H0` | `读@dú@H2` | H0/S1 → H2/S2 | obs_op / obs_op | `evolves_to_path` |
| 读 | `读@dú@H0` | `读@dú@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 读 | `读@dú@H1` | `读@dú@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `evolves_to` |
| 读 | `读@dú@H1` | `读@dú@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 读 | `读@dú@H2` | `读@dú@H4` | H2/S2 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 调 | `调@tiáo@H0` | `调@tiáo@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 调 | `调@tiáo@H0` | `调@tiáo@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 调 | `调@tiáo@H1` | `调@tiáo@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 谐 | `谐@xié@H0` | `谐@xié@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 谐 | `谐@xié@H0` | `谐@xié@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 谐 | `谐@xié@H0` | `谐@xié@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 谐 | `谐@xié@H1` | `谐@xié@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 谐 | `谐@xié@H1` | `谐@xié@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 谐 | `谐@xié@H2` | `谐@xié@H4` | H2/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 象 | `象@xiàng@H0` | `象@xiàng@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 象 | `象@xiàng@H0` | `象@xiàng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 象 | `象@xiàng@H1` | `象@xiàng@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 贯 | `贯@guàn@H1#1` | `贯@guàn@H1#2` | H1/S1 → H1/S1 | pred / step_op | `shift_derives` |
| 贯 | `贯@guàn@H1#1` | `贯@guàn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 资 | `资@zī@H0` | `资@zī@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 资 | `资@zī@H0` | `资@zī@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 资 | `资@zī@H1` | `资@zī@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 距 | `距@jù@H1` | `距@jù@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 转 | `转@zhuǎn@H0` | `转@zhuǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 转 | `转@zhuǎn@H0` | `转@zhuǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 转 | `转@zhuǎn@H1` | `转@zhuǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 辞 | `辞@cí@H0` | `辞@cí@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 辞 | `辞@cí@H0` | `辞@cí@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 辞 | `辞@cí@H1` | `辞@cí@H2` | H1/S1 → H2/S2 | carrier / intervention_op | `shift_derives` |
| 辞 | `辞@cí@H1` | `辞@cí@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 辨 | `辨@biàn@H0` | `辨@biàn@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 辨 | `辨@biàn@H0` | `辨@biàn@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 辨 | `辨@biàn@H1` | `辨@biàn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 述 | `述@shù@H1` | `述@shù@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 迹 | `迹@jì@H0` | `迹@jì@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 迹 | `迹@jì@H0` | `迹@jì@H2` | H0/S1 → H2/S2 | carrier / carrier | `evolves_to_path` |
| 迹 | `迹@jì@H0` | `迹@jì@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 迹 | `迹@jì@H1` | `迹@jì@H2` | H1/S1 → H2/S2 | carrier / carrier | `evolves_to` |
| 迹 | `迹@jì@H1` | `迹@jì@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 迹 | `迹@jì@H2` | `迹@jì@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 退 | `退@tuì@H0` | `退@tuì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 退 | `退@tuì@H0` | `退@tuì@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 退 | `退@tuì@H1` | `退@tuì@H2` | H1/S1 → H2/S2 | step_op / intervention_op | `shift_derives` |
| 退 | `退@tuì@H1` | `退@tuì@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 通 | `通@tōng@H0` | `通@tōng@H1#1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 通 | `通@tōng@H1#1` | `通@tōng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 逸 | `逸@yì@H0` | `逸@yì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 逾 | `逾@yú@H1` | `逾@yú@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 道 | `道@dào@H0` | `道@dào@H1#2` | H0/S1 → H1/S1 | carrier / obs_op | `shift_derives` |
| 道 | `道@dào@H1#1` | `道@dào@H2` | H1/S1 → H2/S3 | meta / meta | `stratum_split` |
| 道 | `道@dào@H1#1` | `道@dào@H3` | H1/S1 → H3/S3 | meta / meta | `conflation_hazard` |
| 道 | `道@dào@H2` | `道@dào@H3` | H2/S3 → H3/S3 | meta / meta | `evolves_to` |
| 释 | `释@shì@H0` | `释@shì@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 释 | `释@shì@H2#2` | `释@shì@H4` | H2/S3 → H4/S1 | meta / meta | `conflation_hazard` |
| 重 | `重@zhòng@H0` | `重@zhòng@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 重 | `重@zhòng@H0` | `重@zhòng@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 重 | `重@zhòng@H1` | `重@zhòng@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 量 | `量@liàng@H0` | `量@liàng@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 量 | `量@liàng@H0` | `量@liàng@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 量 | `量@liàng@H1` | `量@liàng@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 锁 | `锁@suǒ@H0` | `锁@suǒ@H1` | H0/S1 → H1/S1 | carrier / intervention_op | `shift_derives` |
| 锁 | `锁@suǒ@H1` | `锁@suǒ@H3` | H1/S1 → H3/S2 | intervention_op / intervention_op | `evolves_to` |
| 锁 | `锁@suǒ@H1` | `锁@suǒ@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 锁 | `锁@suǒ@H3` | `锁@suǒ@H4` | H3/S2 → H4/S1 | intervention_op / intervention_op | `conflation_hazard` |
| 长 | `长@cháng@H0` | `长@cháng@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 长 | `长@cháng@H0` | `长@cháng@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 长 | `长@cháng@H1` | `长@cháng@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 闭 | `闭@bì@H0` | `闭@bì@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 闭 | `闭@bì@H0` | `闭@bì@H1#2` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 间 | `间@jiān@H0` | `间@jiān@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 降 | `降@jiàng@H0` | `降@jiàng@H1#1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 降 | `降@jiàng@H0` | `降@jiàng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 降 | `降@jiàng@H1#1` | `降@jiàng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 降 | `降@jiàng@H1#1` | `降@jiàng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 限 | `限@xiàn@H0` | `限@xiàn@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 限 | `限@xiàn@H0` | `限@xiàn@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 限 | `限@xiàn@H1` | `限@xiàn@H2` | H1/S1 → H2/S2 | scale / scope | `shift_derives` |
| 限 | `限@xiàn@H1` | `限@xiàn@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 隐 | `隐@yǐn@H0` | `隐@yǐn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 隐 | `隐@yǐn@H0` | `隐@yǐn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 隐 | `隐@yǐn@H1` | `隐@yǐn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 隐 | `隐@yǐn@H1` | `隐@yǐn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 隔 | `隔@gé@H1#1` | `隔@gé@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 隔 | `隔@gé@H1#1` | `隔@gé@H2` | H1/S1 → H2/S2 | pred / pred | `stratum_split` |
| 隔 | `隔@gé@H1#1` | `隔@gé@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 隔 | `隔@gé@H2` | `隔@gé@H4` | H2/S2 → H4/S1 | pred / pred | `stratum_split` |
| 难 | `难@nàn@H1` | `难@nàn@H4` | H1/S1 → H4/S2 | carrier / carrier | `evolves_to` |
| 难 | `难@nán@H0` | `难@nán@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 非 | `非@fēi@H0` | `非@fēi@H1` | H0/S1 → H1/S1 | connective / connective | `evolves_to` |
| 饲 | `饲@sì@H0` | `饲@sì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 饲 | `饲@sì@H0` | `饲@sì@H2` | H0/S1 → H2/S2 | step_op / step_op | `stratum_split` |
| 饲 | `饲@sì@H0` | `饲@sì@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 饲 | `饲@sì@H1` | `饲@sì@H2` | H1/S1 → H2/S2 | step_op / step_op | `stratum_split` |
| 饲 | `饲@sì@H1` | `饲@sì@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 饲 | `饲@sì@H2` | `饲@sì@H4` | H2/S2 → H4/S1 | step_op / step_op | `stratum_split` |
| 验 | `验@yàn@H0` | `验@yàn@H1` | H0/S1 → H1/S1 | carrier / obs_op | `shift_derives` |
| 验 | `验@yàn@H1` | `验@yàn@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `evolves_to` |
| 验 | `验@yàn@H1` | `验@yàn@H4` | H1/S1 → H4/S2 | obs_op / obs_op | `conflation_hazard,stratum_split` |
| 验 | `验@yàn@H2` | `验@yàn@H4` | H2/S2 → H4/S2 | obs_op / obs_op | `evolves_to` |
| 齐 | `齐@qí@H0` | `齐@qí@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 齐 | `齐@qí@H0` | `齐@qí@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 齐 | `齐@qí@H0` | `齐@qí@H4` | H0/S1 → H4/S1 | pred / pred | `conflation_hazard` |
| 齐 | `齐@qí@H1` | `齐@qí@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 齐 | `齐@qí@H1` | `齐@qí@H4` | H1/S1 → H4/S1 | pred / pred | `conflation_hazard` |
| 齐 | `齐@qí@H2` | `齐@qí@H4` | H2/S3 → H4/S1 | pred / pred | `conflation_hazard` |

## RED: Same-Reading / Same-Slot / Same-Era / Same-Stratum Pairs

| Glyph | Sense 1 | Sense 2 | Status | Dynamics | Resolution |
|---|---|---|---|---|---|
| 易 | `易@yì@H1#1` | `易@yì@H1#4` | mapped / mapped | `D-CORE-007` vs `—` | `conflation_hazard` |
| 环 | `环@huán@H4#1` | `环@huán@H4#2` | mapped / mapped | `D-CORE-040` vs `D-ALN-009,D-CORE-044` | `conflation_hazard` |
| 而 | `而@ér@H1#1` | `而@ér@H1#2` | mapped / collision_flagged | `—` vs `—` | `conflation_hazard` |
| 行 | `行@xíng@H1` | `行@xíng@H1#2` | mapped / mapped | `—` vs `—` | `shift_derives` |
| 覆 | `覆@fù@H1#1` | `覆@fù@H1#2` | mapped / mapped | `D-CORE-038` vs `D-CORE-044` | `conflation_hazard` |
| 闭 | `闭@bì@H1` | `闭@bì@H1#2` | mapped / mapped | `D-CORE-014` vs `D-CORE-015` | `shift_derives` |

## Explicit `conflation_hazard` Edges

| From | To | Hazard Kind | Note |
|---|---|---|---|
| `义@yì@H1` | `义@yì@H3` | `wall2_sense_vs_ought` | 同音同形：语义「含义」与规范「道义」跨第二壁。 |
| `之@zhī@H1#1` | `之@zhī@H1#2` | `same_era_slot_ambiguity` | 领属投影与宾格代词同形同音，依句法位置消歧。 |
| `信@xìn@H1` | `信@xìn@H2#2` | `wall2_epistemic_flip` | 高危认识论反转：S1「可验守约」vs S3「免检信仰」，同名相悖！ |
| `信@xìn@H2#2` | `信@xìn@H3` | `s3_merge` | 佛典宗教归信与儒家五常德目同在S3但机制来源迥异。 |
| `信@xìn@H2#2` | `信@xìn@H4` | `wall2_drift` | 防将数学信念更新态(WinningBelief, S2)误作宗教信仰(S3)。 |
| `信@xìn@H3` | `信@xìn@H4` | `wall2_drift` | 防将五常伦理德目混同为概率信念核/比特信息。 |
| `分@fèn@H1` | `分@fèn@H3` | `ontology_moralization` | 高危碰撞：H1 动态配额/位份 vs H3 宋明固化名分（RigidDogma），后者属 S3 教条层。 |
| `刹@chà@H2` | `刹@shā@H4` | `homograph_false_cognate` | 高危假同源：chà（时间/空间极小单位）与 shā（紧急制动机制）字形巧合而词源完全无关。 |
| `刹@chà@H4` | `刹@shā@H4` | `modern_homograph` | 现代汉语中「一刹那(chà)」与「刹车(shā)」易混读误解。 |
| `势@shì@H1` | `势@shì@H2` | `basin_vs_power` | H1 构型吸引域（S1）与 H2 政治「权势/势治」（S3）严禁混为一谈。 |
| `势@shì@H1` | `势@shì@H4` | `basin_vs_potential_field` | H1 吸引域定性趋势与 H4 定量势能/梯度场（storage function）不可直接互代。 |
| `势@shì@H2` | `势@shì@H4` | `—` | 政治「势力」（S3）绝非物理「势能」（S1）。 |
| `化@huà@H1` | `化@huà@H3` | `ontology_moralization` | 勿将 S3 德性化育混作 S1 状态态射。 |
| `历@lì@H1` | `历@lì@H1#2` | `script_merger` | 现代简体合并「歷」（经历迹）与「曆」（历法时标），阅读须辨。 |
| `和@hé@H1` | `和@hè@H1` | `polyphonic_role_swap` | 切勿混淆可从之和(hé, 整体协调谓词)与应和跟随(hè, 动态跟随步算子)。 |
| `和@hé@H3` | `和@hé@H4` | `wall2_moralization` | 严防将宋明太和(S3)混同为可机核的交接和谐(S1)。 |
| `商@shāng@H0` | `商@shāng@H4` | `scientific_borrowing` | 现代数学借译 quotient（商）与 H0 计度初象虽有「除算得商」之远程联想，不可等同。 |
| `商@shāng@H1` | `商@shāng@H4` | `scientific_borrowing` | 高危碰撞：H1 估量/商议 vs H4 数学商集借译（`Quotient` / `IsCausalQuotient`），语义结构截然不同。 |
| `境@jìng@H1` | `境@jìng@H2` | `buddhist_calque` | 高危碰撞：H1 疆界视域（Horizon/Scope）vs H2 唯识所缘（viṣaya），绝不可混为一谈。 |
| `妄@wàng@H2` | `妄@wàng@H4` | `stratum_drift` | 防将佛典虚妄(S3)与检验假阳性(S2)混同。 |
| `安@ān@H1` | `安@ān@H1#2` | `subjective_vs_objective_safety` | 高危碰撞：意动「安之」只刻画观者主观安适，可与真实「危」（虚活不变）并存。 |
| `宜@yí@H1` | `宜@yí@H3` | `wall2_fit_to_ought` | 防将结构适配偷换为伦理应该。 |
| `局@jú@H0` | `局@jú@H4` | `prototype_vs_local` | H0 拘促尺幅仅提供字形，不可等同于 H4 拓扑局部性（Local）。 |
| `局@jú@H1` | `局@jú@H4` | `global_game_vs_local_patch` | H1「棋局」（完整全局博弈）与 H4「局部 Local」（邻域/局部贴片）方向相反！ |
| `常@cháng@H1` | `常@cháng@H2` | `wall1_freq_as_invariant` | 防把高频经验「常见」当成无反例「恒常」。 |
| `常@cháng@H1` | `常@cháng@H3` | `wall2_invariant_as_norm` | 头号「惯常即正当」偷换陷阱。 |
| `应@yìng@H1` | `应@yīng@H2` | `wall2_is_ought_leap` | 头号是/应当偷换陷阱：因果响应(yìng)绝不可推出规范应当(yīng)。 |
| `度@dù@H0` | `度@dù@H4` | `prototype_vs_dim_measure` | H0 张手量尺之实物与 H4 抽象维度/测度不同层。 |
| `度@dù@H1` | `度@dù@H2` | `scale_vs_soteriology` | H1 标尺底线（S1）与 H2 佛典「济度」（U）跨层绝不相通。 |
| `度@dù@H1` | `度@dù@H4` | `dim_vs_measure_vs_floor` | H4「度」兼译维度（dim）与测度（measure），易与 H1 限度/底线混叠。 |
| `度@dù@H2` | `度@dù@H4` | `—` | 佛典「济度」（U）严禁混同于数学测度或维度（S1）。 |
| `当@dāng@H1` | `当@dāng@H3` | `wall2_match_to_ought` | 严防从「相当/当下」(S1)滑向「应当」(S3)。 |
| `当@dāng@H3` | `当@dāng@H4` | `wall2_ought_vs_iff` | 隔离裸「当」(S3)与复合逻辑词「当且仅当」(S1 ↔)。 |
| `律@lǜ@H2` | `律@lǜ@H4` | `fa_vs_s1_confusion` | 防将制度成文法(Fa)直接视作自然动力学必然律(S1)。 |
| `必@bì@H1` | `必@bì@H2` | `wall1_freq_as_necessity` | 防将有限样本反复出现误断为无反例必然。 |
| `恶@è@H1` | `恶@è@H3` | `wall2_moralization` | 防将可观测负向后果(S1)混作绝对形上之恶(S3)。 |
| `愿@yuàn@H0` | `愿@yuàn@H1` | `character_drift` | 防将古义谨厚与后世意愿混同，并守住S3隔离墙。 |
| `承@chéng@H3` | `承@chéng@H4` | `wall2_moralization` | 防将宋明道统承传(S3)混同于可机核交接覆盖工件(S1)。 |
| `护@hù@H3` | `护@hù@H4` | `wall2_drift` | 防将意识形态「护道」(S3)混作可机核安全保护(S1)。 |
| `数@shù@H1` | `数@shù@H2` | `s1_to_u_numerology` | 汉代「术数/气数」（U 层命定）借用数之名，严禁混入可计算算术。 |
| `施@shī@H1#1` | `施@shī@H1#2` | `apply_vs_dostep` | 普通 apply 不保旁道零扰动，绝不可混同为外科 doStep。 |
| `时@shí@H1` | `时@shí@H4` | `chronos_vs_kairos` | 均匀钟表坐标 `t`（chronos）常掩盖错过即不可挽回之时机窗口（kairos）。 |
| `明@míng@H1` | `明@míng@H3` | `ontology_moralization` | 勿把 S3 内在道德光明混同 S1 无歧义可判。 |
| `明@míng@H3` | `明@míng@H4` | `ontology_moralization` | 防将 S3「明德」本体混同 S1 无歧义可判之「明」。 |
| `易@yì@H1#1` | `易@yì@H1#2` | `sanyi_polysemy` | 同读同代：「变易」（无常演化）与「简易」（简明低成本）极易在转述中混同。 |
| `易@yì@H1#1` | `易@yì@H1#3` | `antonymic_polysemy` | 同读同代直接对立：「变易」（非冻结演化）与「不易」（恒常法度）共用一字，混用即违背无常切变名。 |
| `易@yì@H1#1` | `易@yì@H1#4` | `same_era_polysemy` | 同读同代：「变易」（单向演化）与「交易」（双端置换/对合）作用结构不同。 |
| `易@yì@H1#2` | `易@yì@H1#3` | `sanyi_polysemy` | 同读同代：「简易」（低复杂度）易滑向「不易」（永恒不变）之教条假设。 |
| `机@jī@H1` | `机@jī@H2` | `trigger_vs_karma` | H1 临界触发（S1）与 H2 佛典「根机/机缘」（U）不可混淆。 |
| `机@jī@H4#1` | `机@jī@H4#2` | `machine_vs_mechanism_design` | 确定性硬件「机械」（S2）与多主体激励「机制设计」（S1）绝非一事！ |
| `权@quán@H0` | `权@quán@H2` | `institutional_shift` | 器物秤锤(H0)与制度支配力权力(H2)不可混淆。 |
| `权@quán@H0` | `权@quán@H3` | `wall2_and_era_drift` | 器物秤锤(H0)与宋明主权纲常(H3, S3)无推导关系。 |
| `权@quán@H0` | `权@quán@H4` | `era_drift` | H0秤锤仅与H4数值权重保留弱量纲类比，绝不等同于现代法律权利。 |
| `权@quán@H1` | `权@quán@H2` | `institutional_shift` | 动态平衡「权衡」(H1)与制度支配力「权力/权柄」(H2)语义剧变。 |
| `权@quán@H1` | `权@quán@H4` | `era_drift` | 防将先秦权变平衡直接读作现代主权或权利。 |
| `权@quán@H2` | `权@quán@H4` | `modern_triple_merge` | 现代「权」同时混载权力、数值权重与主体权利三义，极易撞车。 |
| `格@gé@H0` | `格@gé@H4` | `prototype_vs_algebra` | H0 木框阻隔仅提供形喻，不等于 H4 代数格（Lattice）公理。 |
| `格@gé@H2#1` | `格@gé@H3#1` | `gewu_three_schools` | 郑玄「格=来」（感通）与朱熹「格物穷理」（即物穷理，S3）训诂截然不同。 |
| `格@gé@H2#1` | `格@gé@H3#2` | `gewu_three_schools` | 郑玄「格=来」与王阳明「格物正心」（心学矫正，S3）绝非同一操作。 |
| `格@gé@H2#2` | `格@gé@H4` | `rulegrid_vs_lattice` | 律格/格式（规范清单）与代数格/海廷格（HeytingFive）不同层。 |
| `格@gé@H3#1` | `格@gé@H3#2` | `gewu_three_schools` | 朱熹「穷理」（obs_op/外求）与王阳明「正心」（intervention_op/内正）为理学-心学核心分歧。 |
| `格@gé@H3#1` | `格@gé@H4` | `s3_to_s1_gewu` | 宋明「格物穷理」（S3）严禁借作现代代数格或实证检验之背书。 |
| `格@gé@H3#2` | `格@gé@H4` | `s3_to_s1_gewu` | 王阳明「格心」（S3）不可混同为代数格或形式写隔离。 |
| `欲@yù@H1` | `欲@yù@H3` | `wall2_preference_vs_vice` | 防将中立偏好前件与宋明道德「私欲」混同。 |
| `止@zhǐ@H1` | `止@zhǐ@H2` | `religious_shift` | 勿把 S3 禅修「止」与 S1 刹停/限制转移混同。 |
| `气@qì@H1` | `气@qì@H3` | `overloaded_meta_term` | 「气」混杂物理流质与道德气质，拒作S1形式原语锚点。 |
| `照@zhào@H1` | `照@zhào@H2` | `religious_shift` | 勿将 S3 般若直照混作 S1 探测照射。 |
| `照@zhào@H2` | `照@zhào@H4` | `religious_shift` | 勿把 S3 般若直照与 S1 探测照射/交叉核对混同。 |
| `状@zhuàng@H1` | `状@zhuàng@H4` | `visible_vs_full_state` | 日常可见情状常漏掉隐态，不可直等形式状态全集。 |
| `环@huán@H4#1` | `环@huán@H4#2` | `ring_vs_loop_red` | 代数环（Ring）与动力学反馈闭环（Loop）同读同层，严禁混用。 |
| `理@lǐ@H1` | `理@lǐ@H3` | `ontology_moralization` | 高危碰撞：H1 治玉纹/自然分理（关系性）vs H3 宋明天理本体（先验绝对化）。 |
| `理@lǐ@H3` | `理@lǐ@H4` | `ontology_moralization` | 防将现代「物理/定理」暗中读成先验绝对的「天理本体」。 |
| `生@shēng@H1` | `生@shēng@H3` | `ontology_moralization` | 勿将 S3 目的论生生本体充作 S1 再生率/涌现动力学。 |
| `界@jiè@H1` | `界@jiè@H2` | `buddhist_dhatu_vs_boundary` | H1 边界与 H2 佛典「界」（dhātu 本体要素）绝不可混同。 |
| `界@jiè@H2` | `界@jiè@H4` | `u_to_s1_dhatu` | 佛典「界（dhātu）」若误译为数学「界（bound）」属 U→S1 越墙混淆。 |
| `界@jiè@H3` | `界@jiè@H4` | `—` | 审美修养「境界」不可等同于形式化边界条件。 |
| `相@xiàng@H1` | `相@xiàng@H2` | `buddhist_calque` | 高危碰撞：先秦审察辅佐之「相」vs 汉唐佛典解脱论表象 `lakṣaṇa`。 |
| `相@xiàng@H1` | `相@xiàng@H4` | `scientific_borrowing` | 高危碰撞：H1 审察辅佐之「相」与 H4 借译自西文 phase 的相态/相变无谱系连续。 |
| `相@xiàng@H2` | `相@xiàng@H4` | `scientific_borrowing` | 高危碰撞：佛典表象 `lakṣaṇa`（S3）vs 近现代物理/动力系统相态 `Phase`（S1），不可混作一谈。 |
| `稳@wěn@H3` | `稳@wěn@H4` | `s3_to_s1_stability` | 气质「稳重」（S3）不可与动力系统稳定性（S1）混淆。 |
| `系@xì@H1` | `系@jì@H1` | `coupling_vs_locking` | 严禁把柔性关系耦合（xì）误读为硬锁自由度（jì）。 |
| `约@yuē@H1` | `约@yuē@H4` | `constraint_vs_quotient` | H1「约束/契约」（限制可行集）与 H4「约化/近似商」（IsEpsApproxQuotient 合并等价类）逻辑不同！ |
| `绝@jué@H2` | `绝@jué@H4` | `u_to_s2_absolute` | H2「绝待」（U）与 H4「绝对值/绝对化」（S2）严禁混为一谈。 |
| `维@wéi@H1` | `维@wéi@H3` | `cord_vs_moral_pillars` | H1 结构纲维（S1）与 H3「四维（礼义廉耻）」道德本体（S3）跨层不同义。 |
| `维@wéi@H1` | `维@wéi@H4` | `cord_vs_dimension` | H1 维系绳索与 H4 线性代数「维度 Dimension」是借词重铸，非语义自然延伸！ |
| `维@wéi@H3` | `维@wéi@H4` | `moral_tetrad_vs_4d` | 「四维」（礼义廉耻）绝不可混同于四维向量空间。 |
| `者@zhě@H1#1` | `者@zhě@H1#2` | `same_era_slot_ambiguity` | 子类型名词化与话题判断标记同形，依句式区分。 |
| `而@ér@H1#1` | `而@ér@H1#2` | `same_era_polarity_flip` | 同一「而」字兼顺承合取与转折限制，须依上下文辨析。 |
| `自@zì@H1#1` | `自@zì@H1#2` | `same_era_slot_ambiguity` | 反身自指(触发Wall 4分层检查)与起点介词「自从」同形。 |
| `节@jié@H0` | `节@jié@H4` | `era_drift` | 竹节初象(H0)与现代图节点(H4)仅存弱分段隐喻。 |
| `节@jié@H1#1` | `节@jié@H3` | `wall2_moralization` | 防将可核验的交接符节混作宋明道德名节(S3)。 |
| `节@jié@H1#1` | `节@jié@H4` | `slot_drift` | 符节(ReceiptToken 交接凭据)与现代图节点(WorldNode 顶点)严禁混同。 |
| `节@jié@H1#2` | `节@jié@H4` | `era_drift` | 时节(周期节律)借喻为图节点时丢失时间循环义。 |
| `节@jié@H3` | `节@jié@H4` | `wall2_and_era_drift` | 宋明名节(S3)与现代图节点(S1)跨壁跨代毫无承继。 |
| `若@ruò@H1#1` | `若@ruò@H1#2` | `conditional_vs_simile` | 防将譬喻类比(H1#2, S2)混充严格条件蕴涵前件(H1#1, S1)。 |
| `藏@cáng@H1` | `藏@zàng@H1` | `polyphonic_slot_split` | 高危碰撞：不可观隐匿纤维 `cáng` 与物理有界储库 `zàng` 分属不同槽位与动力学。 |
| `藏@cáng@H1` | `藏@zàng@H2` | `cross_reading_ontology` | 高危碰撞：S1 隐匿纤维 `cáng` vs S3 如来藏本体库 `zàng`，跨音跨层三重混淆风险。 |
| `藏@zàng@H1` | `藏@zàng@H2` | `buddhist_ontology` | 高危碰撞：H1 有界储库（服从 `StorageEscape`）vs H2 如来藏形上本体库（S3）。 |
| `行@xíng@H1` | `行@xíng@H3` | `ontology_moralization` | 勿把 S1 运行语义与 S3 心性德行践履混同。 |
| `覆@fù@H1#1` | `覆@fù@H1#2` | `enantiosemy_red` | 「覆」同音同期同层并存「覆盖（粘合）」与「倾覆（崩塌）」相反义。 |
| `观@guān@H1` | `观@guān@H2` | `religious_shift` | 勿把 S3 禅修内观直接当作 S1 观测信道。 |
| `观@guān@H2` | `观@guān@H4` | `religious_shift` | 勿将 S3 禅修内观混同 S1 观测映射 `obs : S -> O`。 |
| `解@jiě@H2#2` | `解@jiě@H4` | `u_to_s1_liberation` | H2#2 佛典「解脱」（U）绝不可混同于 H4 数学求解或因子分解（S1）。 |
| `证@zhèng@H1` | `证@zhèng@H2` | `wall2_private_vs_public` | 高危混淆：外部可核见证(H1) vs 不可外检佛典内证(H2, S3)。 |
| `证@zhèng@H1` | `证@zhèng@H4` | `witness_vs_universal_proof` | 个体见证(H1)不等于全称形式证明(H4)。 |
| `证@zhèng@H2` | `证@zhèng@H4` | `wall2_private_vs_formal` | 防将神秘亲证与机器形式证明混为一谈。 |
| `读@dú@H4` | `读@dú@H4#2` | `four_wall_boundary` | 同代同读分墙：U 层隔离阅读不得进入 S1 零公理断言或前提。 |
| `谐@xié@H2` | `谐@xié@H4` | `wall2_drift` | 防将S3礼乐赞美偷换成S1可验证相容条件。 |
| `象@xiàng@H1` | `象@xiàng@H2` | `teleological_omen` | 高危碰撞：H1 关系摹象（model/image）vs H2 汉代天人感应兆象（teleological omen）。 |
| `转@zhuàn@H1` | `转@zhuàn@H2` | `religious_shift` | 勿将物理/算子闭环周转与佛典生死轮回混同。 |
| `道@dào@H1#1` | `道@dào@H3` | `overloaded_meta_term` | 「道」跨S1/S3/U泛化极重，拒作S1形式原语锚点。 |
| `释@shì@H1` | `释@shì@H2#2` | `loanword_transliteration` | 「释氏」为音译专名兼 S3 解脱义，与 S1 释放无推导关系。 |
| `释@shì@H2#2` | `释@shì@H4` | `s3_to_s1_release` | H2#2「释氏/解脱」（S3）不可混入 H4 语义解释或释锁（S1）。 |
| `锁@suǒ@H3` | `锁@suǒ@H4` | `era_drift` | 防将历史封闭制度混同于可证到期解锁之门槛锁。 |
| `闭@bì@H1` | `闭@bì@H4` | `scientific_borrowing` | 高危碰撞：H1 阖门封堵/失补/黑箱 vs H4 借译自 closed 的数学纤维闭合（`Observation.Closed`）。 |
| `间@jiàn@H1#1` | `间@jiàn@H1#2` | `same_reading_role_split` | 同读 jiàn，离间干预（S2）与间歇副词（S1）语境须分明。 |
| `验@yàn@H1` | `验@yàn@H4` | `wall1_finite_vs_universal` | 防把日常「验证通过」误作排除一切未见分支的完备保证。 |
| `齐@qí@H0` | `齐@qí@H4` | `prototype_vs_alignment` | H0 禾麦上平仅指高度均一，绝非 H4 保留差异的共镜对齐（Alignment）。 |
| `齐@qí@H1` | `齐@qí@H4` | `uniformity_vs_alignment` | H4「对齐 Alignment」是保留差异之共镜校准，绝非 H1「整齐划一」（coercive uniformity）！ |
| `齐@qí@H2` | `齐@qí@H4` | `s3_to_s1_alignment` | H2 宗法「齐家」或庄子「齐物」（S3）不可混同于现代 AI 对齐。 |
