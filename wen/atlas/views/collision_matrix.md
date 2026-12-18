# Wen Atlas Collision & Stratification Matrix

## Summary

- `GREEN_ORTHOGONAL`: **1725**
- `YELLOW_DIACHRONIC_OR_STRATUM`: **1126**
- `RED_SAME_SLOT_COLLISION`: **7**
- Explicit `conflation_hazard` edges: **218**

## YELLOW: Diachronic / Stratum / Shift Pairs

| Glyph | Sense 1 | Sense 2 | Era / Stratum | Slots | Documented Via |
|---|---|---|---|---|---|
| 上 | `上@shàng@H0` | `上@shàng@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 上 | `上@shàng@H1` | `上@shàng@H1#2` | H1/S1 → H1/S1 | scope / step_op | `shift_derives` |
| 下 | `下@xià@H0` | `下@xià@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 下 | `下@xià@H1` | `下@xià@H1#2` | H1/S1 → H1/S1 | scope / step_op | `shift_derives` |
| 与 | `与@yù@H1` | `与@yù@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 与 | `与@yǔ@H0` | `与@yǔ@H1` | H0/S1 → H1/S1 | connective / connective | `evolves_to` |
| 丧 | `丧@sàng@H0` | `丧@sàng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 丧 | `丧@sàng@H1` | `丧@sàng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 中 | `中@zhòng@H1` | `中@zhòng@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 为 | `为@wéi@H1` | `为@wéi@H1#2` | H1/S1 → H1/S1 | step_op / carrier | `shift_derives` |
| 主 | `主@zhǔ@H0` | `主@zhǔ@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 主 | `主@zhǔ@H0` | `主@zhǔ@H4` | H0/S1 → H4/Fa | carrier / carrier | `evolves_to_path` |
| 主 | `主@zhǔ@H1` | `主@zhǔ@H4` | H1/S1 → H4/Fa | carrier / carrier | `shift_derives` |
| 举 | `举@jǔ@H0` | `举@jǔ@H1` | H0/S1 → H1/S1 | intervention_op / obs_op | `shift_derives` |
| 举 | `举@jǔ@H0` | `举@jǔ@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to` |
| 举 | `举@jǔ@H1` | `举@jǔ@H2` | H1/S1 → H2/S2 | obs_op / intervention_op | `shift_derives` |
| 举 | `举@jǔ@H1` | `举@jǔ@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 久 | `久@jiǔ@H0` | `久@jiǔ@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 义 | `义@yì@H1` | `义@yì@H1#2` | H1/S1 → H1/S1 | carrier / obs_op | `shift_derives` |
| 义 | `义@yì@H1` | `义@yì@H2` | H1/S1 → H2/Fa | carrier / carrier | `stratum_split` |
| 乐 | `乐@lè@H1` | `乐@lè@H4` | H1/S3 → H4/S3 | modal / scale | `shift_derives` |
| 予 | `予@yǔ@H0` | `予@yǔ@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 予 | `予@yǔ@H0` | `予@yǔ@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `stratum_split` |
| 予 | `予@yǔ@H0` | `予@yǔ@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 予 | `予@yǔ@H1` | `予@yǔ@H2` | H1/S1 → H2/S2 | intervention_op / intervention_op | `stratum_split` |
| 予 | `予@yǔ@H1` | `予@yǔ@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 予 | `予@yǔ@H2` | `予@yǔ@H4` | H2/S2 → H4/S1 | intervention_op / intervention_op | `stratum_split` |
| 于 | `于@yú@H1` | `于@yú@H4` | H1/S1 → H4/S2 | scope / scope | `evolves_to` |
| 亏 | `亏@kuī@H0` | `亏@kuī@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 亏 | `亏@kuī@H1` | `亏@kuī@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 亡 | `亡@wáng@H1` | `亡@wáng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 亡 | `亡@wáng@H1` | `亡@wáng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 人 | `人@rén@H0` | `人@rén@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 人 | `人@rén@H0` | `人@rén@H2` | H0/S1 → H2/Fa | carrier / carrier | `stratum_split` |
| 人 | `人@rén@H0` | `人@rén@H4` | H0/S1 → H4/S2 | carrier / carrier | `evolves_to_path` |
| 人 | `人@rén@H1` | `人@rén@H2` | H1/S1 → H2/Fa | carrier / carrier | `stratum_split` |
| 人 | `人@rén@H1` | `人@rén@H4` | H1/S1 → H4/S2 | carrier / carrier | `evolves_to` |
| 人 | `人@rén@H2` | `人@rén@H4` | H2/Fa → H4/S2 | carrier / carrier | `stratum_split` |
| 仁 | `仁@rén@H2` | `仁@rén@H3` | H2/S3 → H3/S3 | meta / meta | `evolves_to` |
| 仁 | `仁@rén@H2` | `仁@rén@H4` | H2/S3 → H4/S3 | meta / meta | `evolves_to_path` |
| 仁 | `仁@rén@H3` | `仁@rén@H4` | H3/S3 → H4/S3 | meta / meta | `evolves_to_path` |
| 从 | `从@cóng@H0` | `从@cóng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 他 | `他@tā@H0` | `他@tā@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 他 | `他@tā@H0` | `他@tā@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 他 | `他@tā@H1` | `他@tā@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 任 | `任@rèn@H1#1` | `任@rèn@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 传 | `传@chuán@H0` | `传@chuán@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 传 | `传@chuán@H0` | `传@chuán@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 传 | `传@chuán@H1` | `传@chuán@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 传 | `传@zhuàn@H1` | `传@zhuàn@H2` | H1/S2 → H2/S2 | carrier / carrier | `evolves_to,shift_derives` |
| 伪 | `伪@wěi@H0` | `伪@wěi@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 伪 | `伪@wěi@H2` | `伪@wěi@H4` | H2/S2 → H4/S1 | pred / pred | `evolves_to` |
| 估 | `估@gū@H2` | `估@gū@H3` | H2/S2 → H3/S2 | obs_op / obs_op | `evolves_to` |
| 估 | `估@gū@H2` | `估@gū@H4` | H2/S2 → H4/S2 | obs_op / obs_op | `evolves_to_path` |
| 估 | `估@gū@H3` | `估@gū@H4` | H3/S2 → H4/S2 | obs_op / obs_op | `evolves_to` |
| 低 | `低@dī@H0` | `低@dī@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 体 | `体@tǐ@H0` | `体@tǐ@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 体 | `体@tǐ@H0` | `体@tǐ@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 体 | `体@tǐ@H1` | `体@tǐ@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 体 | `体@tǐ@H2` | `体@tǐ@H3` | H2/U → H3/S3 | meta / meta | `evolves_to` |
| 余 | `余@yú@H0` | `余@yú@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 余 | `余@yú@H0` | `余@yú@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 余 | `余@yú@H1` | `余@yú@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 作 | `作@zuò@H0` | `作@zuò@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 作 | `作@zuò@H1` | `作@zuò@H1#2` | H1/S1 → H1/S1 | step_op / carrier | `shift_derives` |
| 信 | `信@xìn@H0` | `信@xìn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 信 | `信@xìn@H0` | `信@xìn@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 信 | `信@xìn@H1` | `信@xìn@H2#1` | H1/S1 → H2/S2 | pred / carrier | `shift_derives` |
| 信 | `信@xìn@H1` | `信@xìn@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 信 | `信@xìn@H2#1` | `信@xìn@H4` | H2/S2 → H4/S2 | carrier / carrier | `evolves_to` |
| 修 | `修@xiū@H0` | `修@xiū@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 修 | `修@xiū@H0` | `修@xiū@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 修 | `修@xiū@H1` | `修@xiū@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 倒 | `倒@dào@H1` | `倒@dào@H4` | H1/S1 → H4/S1 | adverb / step_op | `shift_derives` |
| 倒 | `倒@dǎo@H0` | `倒@dǎo@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 假 | `假@jiǎ@H2` | `假@jiǎ@H4` | H2/S2 → H4/S1 | pred / pred | `conflation_hazard` |
| 偏 | `偏@piān@H0` | `偏@piān@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 偏 | `偏@piān@H0` | `偏@piān@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 偏 | `偏@piān@H1` | `偏@piān@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 偶 | `偶@ǒu@H1` | `偶@ǒu@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 储 | `储@chǔ@H0` | `储@chǔ@H1#2` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 储 | `储@chǔ@H1` | `储@chǔ@H1#2` | H1/S1 → H1/S1 | scale / step_op | `shift_derives` |
| 储 | `储@chǔ@H1` | `储@chǔ@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 先 | `先@xiān@H1` | `先@xiān@H1#2` | H1/S1 → H1/S1 | scale / intervention_op | `shift_derives` |
| 全 | `全@quán@H0` | `全@quán@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 全 | `全@quán@H0` | `全@quán@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 全 | `全@quán@H1` | `全@quán@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 全 | `全@quán@H1` | `全@quán@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 兴 | `兴@xīng@H0` | `兴@xīng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 兴 | `兴@xīng@H1` | `兴@xīng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 养 | `养@yǎng@H0` | `养@yǎng@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 养 | `养@yǎng@H0` | `养@yǎng@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to_path` |
| 养 | `养@yǎng@H0` | `养@yǎng@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 养 | `养@yǎng@H1` | `养@yǎng@H1#2` | H1/S1 → H1/S1 | intervention_op / step_op | `shift_derives` |
| 养 | `养@yǎng@H1` | `养@yǎng@H2` | H1/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to` |
| 养 | `养@yǎng@H1` | `养@yǎng@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 养 | `养@yǎng@H2` | `养@yǎng@H4` | H2/S2 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 兼 | `兼@jiān@H0` | `兼@jiān@H1#1` | H0/S1 → H1/S1 | connective / connective | `evolves_to` |
| 内 | `内@nèi@H0` | `内@nèi@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 内 | `内@nèi@H0` | `内@nèi@H4` | H0/S1 → H4/S1 | scope / scope | `evolves_to_path` |
| 内 | `内@nèi@H1` | `内@nèi@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
| 决 | `决@jué@H0` | `决@jué@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 决 | `决@jué@H0` | `决@jué@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to` |
| 决 | `决@jué@H1` | `决@jué@H2` | H1/S1 → H2/S2 | intervention_op / intervention_op | `shift_derives` |
| 减 | `减@jiǎn@H0` | `减@jiǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 减 | `减@jiǎn@H0` | `减@jiǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 减 | `减@jiǎn@H1` | `减@jiǎn@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 减 | `减@jiǎn@H1` | `减@jiǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 分 | `分@fèn@H1` | `分@fèn@H3` | H1/S1 → H3/S3 | scale / modal | `shift_derives` |
| 分 | `分@fēn@H0` | `分@fēn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 分 | `分@fēn@H1` | `分@fēn@H4` | H1/S1 → H4/S1 | step_op / obs_op | `shift_derives` |
| 切 | `切@qiè@H1` | `切@qiè@H2` | H1/S1 → H2/S2 | pred / pred | `stratum_split` |
| 切 | `切@qiē@H0` | `切@qiē@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 切 | `切@qiē@H0` | `切@qiē@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 切 | `切@qiē@H1` | `切@qiē@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 刚 | `刚@gāng@H0` | `刚@gāng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 刚 | `刚@gāng@H0` | `刚@gāng@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 刚 | `刚@gāng@H0` | `刚@gāng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to` |
| 刚 | `刚@gāng@H1` | `刚@gāng@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 刚 | `刚@gāng@H1` | `刚@gāng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 刚 | `刚@gāng@H2` | `刚@gāng@H4` | H2/S3 → H4/S1 | pred / pred | `stratum_split` |
| 删 | `删@shān@H0` | `删@shān@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 删 | `删@shān@H0` | `删@shān@H4` | H0/S1 → H4/S2 | intervention_op / intervention_op | `evolves_to_path` |
| 删 | `删@shān@H1` | `删@shān@H4` | H1/S1 → H4/S2 | intervention_op / intervention_op | `conflation_hazard,evolves_to,stratum_split` |
| 判 | `判@pàn@H0` | `判@pàn@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to_path` |
| 判 | `判@pàn@H1` | `判@pàn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 利 | `利@lì@H1` | `利@lì@H4` | H1/S2 → H4/S3 | scale / scale | `conflation_hazard,shift_derives` |
| 别 | `别@bié@H1` | `别@bié@H1#2` | H1/S1 → H1/S1 | obs_op / intervention_op | `shift_derives` |
| 别 | `别@bié@H1` | `别@bié@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 刹 | `刹@chà@H2` | `刹@chà@H4` | H2/S3 → H4/S2 | scale / scale | `evolves_to` |
| 前 | `前@qián@H0` | `前@qián@H1#2` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 前 | `前@qián@H1` | `前@qián@H1#2` | H1/S1 → H1/S1 | scope / step_op | `shift_derives` |
| 前 | `前@qián@H1` | `前@qián@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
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
| 化 | `化@huà@H1` | `化@huà@H3` | H1/S1 → H3/S3 | step_op / pred | `shift_derives` |
| 化 | `化@huà@H1` | `化@huà@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 升 | `升@shēng@H1#1` | `升@shēng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 升 | `升@shēng@H1#1` | `升@shēng@H2` | H1/S1 → H2/S3 | step_op / step_op | `stratum_split` |
| 升 | `升@shēng@H1#1` | `升@shēng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 升 | `升@shēng@H2` | `升@shēng@H4` | H2/S3 → H4/S1 | step_op / step_op | `stratum_split` |
| 单 | `单@dān@H1` | `单@dān@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 占 | `占@zhān@H0` | `占@zhān@H1` | H0/S1 → H1/S2 | obs_op / obs_op | `evolves_to,stratum_split` |
| 危 | `危@wēi@H0` | `危@wēi@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 危 | `危@wēi@H0` | `危@wēi@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 危 | `危@wēi@H1` | `危@wēi@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 危 | `危@wēi@H1` | `危@wēi@H1#3` | H1/S1 → H1/S1 | pred / obs_op | `shift_derives` |
| 危 | `危@wēi@H1` | `危@wēi@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 卷 | `卷@juǎn@H0` | `卷@juǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 卷 | `卷@juǎn@H0` | `卷@juǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 卷 | `卷@juǎn@H1` | `卷@juǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 历 | `历@lì@H0` | `历@lì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 历 | `历@lì@H1#2` | `历@lì@H2` | H1/S2 → H2/S2 | scale / scale | `evolves_to` |
| 压 | `压@yā@H0` | `压@yā@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 厚 | `厚@hòu@H0` | `厚@hòu@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 厚 | `厚@hòu@H1` | `厚@hòu@H4` | H1/S1 → H4/S1 | pred / scale | `shift_derives` |
| 参 | `参@cān@H0` | `参@cān@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 及 | `及@jí@H0` | `及@jí@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 友 | `友@yǒu@H1` | `友@yǒu@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to,shift_derives` |
| 双 | `双@shuāng@H1` | `双@shuāng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 反 | `反@fǎn@H0` | `反@fǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 反 | `反@fǎn@H0` | `反@fǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 反 | `反@fǎn@H1` | `反@fǎn@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 反 | `反@fǎn@H1` | `反@fǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 取 | `取@qǔ@H0` | `取@qǔ@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 取 | `取@qǔ@H0` | `取@qǔ@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 取 | `取@qǔ@H1` | `取@qǔ@H1#2` | H1/S1 → H1/S1 | intervention_op / carrier | `shift_derives` |
| 取 | `取@qǔ@H1` | `取@qǔ@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 变 | `变@biàn@H0` | `变@biàn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 变 | `变@biàn@H0` | `变@biàn@H2` | H0/S1 → H2/S2 | step_op / step_op | `evolves_to_path` |
| 变 | `变@biàn@H0` | `变@biàn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 变 | `变@biàn@H1` | `变@biàn@H2` | H1/S1 → H2/S2 | step_op / step_op | `evolves_to` |
| 变 | `变@biàn@H1` | `变@biàn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 变 | `变@biàn@H2` | `变@biàn@H4` | H2/S2 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 叠 | `叠@dié@H0` | `叠@dié@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 叠 | `叠@dié@H0` | `叠@dié@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 叠 | `叠@dié@H1` | `叠@dié@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 可 | `可@kě@H1` | `可@kě@H2` | H1/S1 → H2/S2 | modal / modal | `stratum_split` |
| 右 | `右@yòu@H1` | `右@yòu@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
| 合 | `合@hé@H0` | `合@hé@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 合 | `合@hé@H0` | `合@hé@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 合 | `合@hé@H1` | `合@hé@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 同 | `同@tóng@H0` | `同@tóng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 同 | `同@tóng@H0` | `同@tóng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 同 | `同@tóng@H1` | `同@tóng@H1#2` | H1/S1 → H1/S2 | pred / obs_op | `shift_derives` |
| 同 | `同@tóng@H1` | `同@tóng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 名 | `名@míng@H0` | `名@míng@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 名 | `名@míng@H0` | `名@míng@H2` | H0/S1 → H2/S2 | carrier / carrier | `stratum_split` |
| 名 | `名@míng@H0` | `名@míng@H3` | H0/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 名 | `名@míng@H0` | `名@míng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 名 | `名@míng@H1` | `名@míng@H1#2` | H1/S1 → H1/S1 | carrier / intervention_op | `shift_derives` |
| 名 | `名@míng@H1` | `名@míng@H2` | H1/S1 → H2/S2 | carrier / carrier | `stratum_split` |
| 名 | `名@míng@H1` | `名@míng@H3` | H1/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 名 | `名@míng@H1` | `名@míng@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 名 | `名@míng@H2` | `名@míng@H3` | H2/S2 → H3/S3 | carrier / carrier | `stratum_split` |
| 名 | `名@míng@H2` | `名@míng@H4` | H2/S2 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 名 | `名@míng@H3` | `名@míng@H4` | H3/S3 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 后 | `后@hòu@H0` | `后@hòu@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 命 | `命@mìng@H1` | `命@mìng@H4` | H1/S3 → H4/S2 | carrier / carrier | `evolves_to` |
| 命 | `命@mìng@H2` | `命@mìng@H3` | H2/Fa → H3/S3 | meta / meta | `stratum_split` |
| 和 | `和@hé@H0` | `和@hé@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 和 | `和@hé@H0` | `和@hé@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 和 | `和@hé@H0` | `和@hé@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 和 | `和@hé@H1` | `和@hé@H2` | H1/S1 → H2/S2 | pred / intervention_op | `shift_derives` |
| 和 | `和@hé@H1` | `和@hé@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 和 | `和@hé@H1` | `和@hé@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to,shift_derives` |
| 和 | `和@hé@H3` | `和@hé@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 唯 | `唯@wéi@H1` | `唯@wéi@H2` | H1/S1 → H2/S2 | scope / scope | `evolves_to` |
| 商 | `商@shāng@H0` | `商@shāng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 商 | `商@shāng@H0` | `商@shāng@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 商 | `商@shāng@H1` | `商@shāng@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `conflation_hazard,shift_derives` |
| 器 | `器@qì@H0` | `器@qì@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 器 | `器@qì@H0` | `器@qì@H2` | H0/S1 → H2/U | carrier / carrier | `stratum_split` |
| 器 | `器@qì@H0` | `器@qì@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 器 | `器@qì@H1` | `器@qì@H2` | H1/S1 → H2/U | carrier / carrier | `stratum_split` |
| 器 | `器@qì@H1` | `器@qì@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 器 | `器@qì@H2` | `器@qì@H4` | H2/U → H4/S1 | carrier / carrier | `stratum_split` |
| 噪 | `噪@zào@H0` | `噪@zào@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 回 | `回@huí@H0` | `回@huí@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 圆 | `圆@yuán@H0` | `圆@yuán@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 圆 | `圆@yuán@H0` | `圆@yuán@H2` | H0/S1 → H2/S3 | pred / pred | `evolves_to_path` |
| 圆 | `圆@yuán@H1` | `圆@yuán@H2` | H1/S1 → H2/S3 | pred / pred | `evolves_to,stratum_split` |
| 均 | `均@jūn@H0` | `均@jūn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 均 | `均@jūn@H0` | `均@jūn@H3` | H0/S1 → H3/S3 | pred / pred | `evolves_to_path` |
| 均 | `均@jūn@H1` | `均@jūn@H3` | H1/S1 → H3/S3 | pred / pred | `evolves_to,stratum_split` |
| 塞 | `塞@sè@H0` | `塞@sè@H1#2` | H0/S1 → H1/S1 | intervention_op / intervention_op | `shift_derives` |
| 塞 | `塞@sè@H1#1` | `塞@sè@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 境 | `境@jìng@H0` | `境@jìng@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 境 | `境@jìng@H0` | `境@jìng@H4` | H0/S1 → H4/S1 | scope / scope | `evolves_to_path` |
| 境 | `境@jìng@H1` | `境@jìng@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
| 增 | `增@zēng@H0` | `增@zēng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 增 | `增@zēng@H1` | `增@zēng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 处 | `处@chù@H1` | `处@chù@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to,shift_derives` |
| 复 | `复@fù@H0` | `复@fù@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 复 | `复@fù@H0` | `复@fù@H2` | H0/S1 → H2/S2 | step_op / step_op | `evolves_to_path` |
| 复 | `复@fù@H0` | `复@fù@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 复 | `复@fù@H1` | `复@fù@H2` | H1/S1 → H2/S2 | step_op / step_op | `evolves_to` |
| 复 | `复@fù@H1` | `复@fù@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 复 | `复@fù@H2` | `复@fù@H4` | H2/S2 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 外 | `外@wài@H0` | `外@wài@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 外 | `外@wài@H0` | `外@wài@H4` | H0/S1 → H4/S1 | scope / scope | `evolves_to_path` |
| 外 | `外@wài@H1` | `外@wài@H1#2` | H1/S1 → H1/S2 | scope / intervention_op | `shift_derives` |
| 外 | `外@wài@H1` | `外@wài@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
| 多 | `多@duō@H0` | `多@duō@H1` | H0/S1 → H1/S1 | quantifier / quantifier | `evolves_to` |
| 大 | `大@dà@H0` | `大@dà@H3` | H0/S1 → H3/S3 | pred / pred | `evolves_to_path` |
| 大 | `大@dà@H1` | `大@dà@H4` | H1/S1 → H4/S1 | scale / scale | `shift_derives` |
| 天 | `天@tiān@H0` | `天@tiān@H4` | H0/S1 → H4/S2 | carrier / carrier | `evolves_to` |
| 天 | `天@tiān@H2` | `天@tiān@H3` | H2/S3 → H3/S3 | meta / meta | `evolves_to` |
| 失 | `失@shī@H0` | `失@shī@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 失 | `失@shī@H1` | `失@shī@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 夺 | `夺@duó@H0` | `夺@duó@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 夺 | `夺@duó@H0` | `夺@duó@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `stratum_split` |
| 夺 | `夺@duó@H0` | `夺@duó@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 夺 | `夺@duó@H1` | `夺@duó@H2` | H1/S1 → H2/S2 | intervention_op / intervention_op | `stratum_split` |
| 夺 | `夺@duó@H1` | `夺@duó@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 夺 | `夺@duó@H2` | `夺@duó@H4` | H2/S2 → H4/S1 | intervention_op / intervention_op | `stratum_split` |
| 奇 | `奇@jī@H0` | `奇@jī@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 奇 | `奇@jī@H0` | `奇@jī@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 奇 | `奇@jī@H1` | `奇@jī@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 奇 | `奇@qí@H1` | `奇@qí@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 契 | `契@qì@H0` | `契@qì@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 契 | `契@qì@H0` | `契@qì@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 契 | `契@qì@H1` | `契@qì@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to,shift_derives` |
| 好 | `好@hǎo@H0` | `好@hǎo@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 好 | `好@hǎo@H0` | `好@hǎo@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 好 | `好@hǎo@H1` | `好@hǎo@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 妄 | `妄@wàng@H0` | `妄@wàng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 妄 | `妄@wàng@H0` | `妄@wàng@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 妄 | `妄@wàng@H0` | `妄@wàng@H4` | H0/S1 → H4/S2 | pred / pred | `evolves_to_path` |
| 妄 | `妄@wàng@H1` | `妄@wàng@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 妄 | `妄@wàng@H1` | `妄@wàng@H4` | H1/S1 → H4/S2 | pred / pred | `evolves_to,shift_derives` |
| 妄 | `妄@wàng@H2` | `妄@wàng@H4` | H2/S3 → H4/S2 | pred / pred | `conflation_hazard` |
| 始 | `始@shǐ@H0` | `始@shǐ@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 始 | `始@shǐ@H1` | `始@shǐ@H1#2` | H1/S1 → H1/S1 | scale / intervention_op | `shift_derives` |
| 始 | `始@shǐ@H3` | `始@shǐ@H4` | H3/S3 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 存 | `存@cún@H0` | `存@cún@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 存 | `存@cún@H0` | `存@cún@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 存 | `存@cún@H1` | `存@cún@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 存 | `存@cún@H1` | `存@cún@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 宁 | `宁@níng@H0` | `宁@níng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 宁 | `宁@níng@H0` | `宁@níng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 宁 | `宁@níng@H1` | `宁@níng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 守 | `守@shǒu@H0` | `守@shǒu@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 守 | `守@shǒu@H0` | `守@shǒu@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 守 | `守@shǒu@H1` | `守@shǒu@H2` | H1/S1 → H2/S2 | intervention_op / carrier | `shift_derives` |
| 守 | `守@shǒu@H1` | `守@shǒu@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 安 | `安@ān@H0` | `安@ān@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 安 | `安@ān@H0` | `安@ān@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 安 | `安@ān@H1` | `安@ān@H1#2` | H1/S1 → H1/S2 | pred / obs_op | `shift_derives` |
| 安 | `安@ān@H1` | `安@ān@H1#3` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 安 | `安@ān@H1` | `安@ān@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 定 | `定@dìng@H0` | `定@dìng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 定 | `定@dìng@H1` | `定@dìng@H4` | H1/S1 → H4/S1 | intervention_op / pred | `shift_derives` |
| 宜 | `宜@yí@H0` | `宜@yí@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 宜 | `宜@yí@H0` | `宜@yí@H2` | H0/S1 → H2/S2 | pred / pred | `evolves_to` |
| 宜 | `宜@yí@H1` | `宜@yí@H1#2` | H1/S1 → H1/S3 | pred / modal | `shift_derives` |
| 宜 | `宜@yí@H1` | `宜@yí@H2` | H1/S1 → H2/S2 | pred / pred | `stratum_split` |
| 宜 | `宜@yí@H1#2` | `宜@yí@H3` | H1/S3 → H3/S3 | modal / modal | `evolves_to` |
| 实 | `实@shí@H0` | `实@shí@H3` | H0/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 实 | `实@shí@H0` | `实@shí@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 实 | `实@shí@H3` | `实@shí@H4` | H3/S3 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 审 | `审@shěn@H0` | `审@shěn@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 审 | `审@shěn@H0` | `审@shěn@H2` | H0/S1 → H2/S2 | obs_op / obs_op | `stratum_split` |
| 审 | `审@shěn@H0` | `审@shěn@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 审 | `审@shěn@H1` | `审@shěn@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `stratum_split` |
| 审 | `审@shěn@H1` | `审@shěn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 审 | `审@shěn@H2` | `审@shěn@H4` | H2/S2 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 客 | `客@kè@H0` | `客@kè@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 害 | `害@hài@H0` | `害@hài@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 害 | `害@hài@H1` | `害@hài@H4` | H1/S1 → H4/S1 | pred / carrier | `shift_derives` |
| 容 | `容@róng@H0` | `容@róng@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 容 | `容@róng@H0` | `容@róng@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 容 | `容@róng@H1` | `容@róng@H1#2` | H1/S1 → H1/S1 | scale / intervention_op | `shift_derives` |
| 容 | `容@róng@H1` | `容@róng@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 宽 | `宽@kuān@H0` | `宽@kuān@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 宽 | `宽@kuān@H1` | `宽@kuān@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 察 | `察@chá@H0` | `察@chá@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 察 | `察@chá@H0` | `察@chá@H2` | H0/S1 → H2/S2 | obs_op / obs_op | `evolves_to_path` |
| 察 | `察@chá@H0` | `察@chá@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 察 | `察@chá@H1` | `察@chá@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `evolves_to` |
| 察 | `察@chá@H1` | `察@chá@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 察 | `察@chá@H2` | `察@chá@H4` | H2/S2 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 小 | `小@xiǎo@H0` | `小@xiǎo@H3` | H0/S1 → H3/S3 | pred / pred | `evolves_to_path` |
| 小 | `小@xiǎo@H1` | `小@xiǎo@H4` | H1/S1 → H4/S1 | scale / scale | `shift_derives` |
| 少 | `少@shǎo@H0` | `少@shǎo@H1` | H0/S1 → H1/S1 | quantifier / quantifier | `evolves_to` |
| 少 | `少@shǎo@H1` | `少@shǎo@H4` | H1/S1 → H4/S1 | quantifier / scale | `shift_derives` |
| 尽 | `尽@jìn@H0` | `尽@jìn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 尽 | `尽@jìn@H0` | `尽@jìn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 尽 | `尽@jìn@H1` | `尽@jìn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 尽 | `尽@jìn@H1` | `尽@jìn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 尾 | `尾@wěi@H0` | `尾@wěi@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 尾 | `尾@wěi@H0` | `尾@wěi@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 尾 | `尾@wěi@H1` | `尾@wěi@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 局 | `局@jú@H0` | `局@jú@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 局 | `局@jú@H0` | `局@jú@H4` | H0/S1 → H4/S1 | scope / scope | `conflation_hazard` |
| 局 | `局@jú@H1` | `局@jú@H4` | H1/S1 → H4/S1 | scope / scope | `conflation_hazard` |
| 层 | `层@céng@H0` | `层@céng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 展 | `展@zhǎn@H0` | `展@zhǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 展 | `展@zhǎn@H0` | `展@zhǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 展 | `展@zhǎn@H1` | `展@zhǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 屡 | `屡@lǚ@H1` | `屡@lǚ@H4` | H1/S1 → H4/S1 | modal / modal | `evolves_to` |
| 岁 | `岁@suì@H0` | `岁@suì@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 岁 | `岁@suì@H0` | `岁@suì@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 岁 | `岁@suì@H1` | `岁@suì@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 左 | `左@zuǒ@H1` | `左@zuǒ@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
| 巨 | `巨@jù@H1` | `巨@jù@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 差 | `差@chā@H1` | `差@chā@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 差 | `差@cī@H0` | `差@cī@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 己 | `己@jǐ@H0` | `己@jǐ@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 己 | `己@jǐ@H0` | `己@jǐ@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 己 | `己@jǐ@H1` | `己@jǐ@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 已 | `已@yǐ@H0` | `已@yǐ@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 师 | `师@shī@H0` | `师@shī@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 师 | `师@shī@H0` | `师@shī@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 师 | `师@shī@H1` | `师@shī@H4` | H1/S1 → H4/S1 | carrier / carrier | `shift_derives` |
| 常 | `常@cháng@H0` | `常@cháng@H1#2` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 常 | `常@cháng@H0` | `常@cháng@H3` | H0/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 常 | `常@cháng@H1` | `常@cháng@H1#2` | H1/S1 → H1/S1 | pred / carrier | `shift_derives` |
| 常 | `常@cháng@H1#2` | `常@cháng@H3` | H1/S1 → H3/S3 | carrier / carrier | `conflation_hazard` |
| 平 | `平@píng@H0` | `平@píng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 平 | `平@píng@H0` | `平@píng@H3` | H0/S1 → H3/S3 | pred / pred | `evolves_to_path` |
| 平 | `平@píng@H0` | `平@píng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 平 | `平@píng@H1` | `平@píng@H3` | H1/S1 → H3/S3 | pred / pred | `evolves_to,stratum_split` |
| 平 | `平@píng@H1` | `平@píng@H4` | H1/S1 → H4/S1 | pred / pred | `shift_derives` |
| 平 | `平@píng@H3` | `平@píng@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard,evolves_to,stratum_split` |
| 并 | `并@bìng@H1` | `并@bìng@H1#2` | H1/S1 → H1/S1 | connective / carrier | `shift_derives` |
| 应 | `应@yìng@H0` | `应@yìng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 应 | `应@yìng@H0` | `应@yìng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 应 | `应@yìng@H1` | `应@yìng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 应 | `应@yīng@H2` | `应@yīng@H3` | H2/S3 → H3/S3 | modal / modal | `evolves_to` |
| 底 | `底@dǐ@H1` | `底@dǐ@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 废 | `废@fèi@H1` | `废@fèi@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 度 | `度@dù@H0` | `度@dù@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 度 | `度@dù@H0` | `度@dù@H4` | H0/S1 → H4/S1 | scale / scale | `conflation_hazard` |
| 度 | `度@dù@H1` | `度@dù@H4` | H1/S1 → H4/S1 | scale / scale | `conflation_hazard` |
| 开 | `开@kāi@H0` | `开@kāi@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 开 | `开@kāi@H0` | `开@kāi@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 开 | `开@kāi@H1` | `开@kāi@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 异 | `异@yì@H0` | `异@yì@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 异 | `异@yì@H0` | `异@yì@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 异 | `异@yì@H1` | `异@yì@H1#2` | H1/S1 → H1/S3 | pred / obs_op | `shift_derives` |
| 异 | `异@yì@H1` | `异@yì@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 引 | `引@yǐn@H0` | `引@yǐn@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 引 | `引@yǐn@H0` | `引@yǐn@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 引 | `引@yǐn@H1` | `引@yǐn@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 弛 | `弛@chí@H0` | `弛@chí@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 弛 | `弛@chí@H0` | `弛@chí@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 弛 | `弛@chí@H1` | `弛@chí@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 张 | `张@zhāng@H0` | `张@zhāng@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 张 | `张@zhāng@H1` | `张@zhāng@H4` | H1/S1 → H4/S1 | intervention_op / scale | `shift_derives` |
| 归 | `归@guī@H0` | `归@guī@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 归 | `归@guī@H0` | `归@guī@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 归 | `归@guī@H1` | `归@guī@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 当 | `当@dāng@H1` | `当@dāng@H1#2` | H1/S1 → H1/S3 | scope / modal | `shift_derives` |
| 当 | `当@dāng@H1#2` | `当@dāng@H3` | H1/S3 → H3/S3 | modal / modal | `evolves_to` |
| 录 | `录@lù@H0` | `录@lù@H1` | H0/S1 → H1/S1 | carrier / obs_op | `shift_derives` |
| 录 | `录@lù@H0` | `录@lù@H2` | H0/S1 → H2/S2 | carrier / carrier | `evolves_to` |
| 录 | `录@lù@H0` | `录@lù@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 录 | `录@lù@H2` | `录@lù@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to` |
| 形 | `形@xíng@H0` | `形@xíng@H2` | H0/S1 → H2/U | carrier / carrier | `stratum_split` |
| 形 | `形@xíng@H0` | `形@xíng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 形 | `形@xíng@H2` | `形@xíng@H4` | H2/U → H4/S1 | carrier / carrier | `stratum_split` |
| 彼 | `彼@bǐ@H0` | `彼@bǐ@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 彼 | `彼@bǐ@H0` | `彼@bǐ@H4` | H0/S1 → H4/S1 | scope / scope | `evolves_to_path` |
| 彼 | `彼@bǐ@H1` | `彼@bǐ@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
| 往 | `往@wǎng@H0` | `往@wǎng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 待 | `待@dài@H0` | `待@dài@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 待 | `待@dài@H0` | `待@dài@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 待 | `待@dài@H1` | `待@dài@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 待 | `待@dài@H1` | `待@dài@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 律 | `律@lǜ@H1` | `律@lǜ@H1#2` | H1/S1 → H1/S1 | carrier / intervention_op | `shift_derives` |
| 律 | `律@lǜ@H1` | `律@lǜ@H2` | H1/S1 → H2/Fa | carrier / carrier | `stratum_split` |
| 律 | `律@lǜ@H1` | `律@lǜ@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 律 | `律@lǜ@H2` | `律@lǜ@H4` | H2/Fa → H4/S1 | carrier / carrier | `conflation_hazard` |
| 得 | `得@dé@H0` | `得@dé@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 得 | `得@dé@H1` | `得@dé@H1#2` | H1/S1 → H1/S1 | step_op / carrier | `shift_derives` |
| 微 | `微@wēi@H0` | `微@wēi@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 德 | `德@dé@H2` | `德@dé@H3` | H2/S3 → H3/S3 | meta / meta | `evolves_to_path` |
| 德 | `德@dé@H2` | `德@dé@H4` | H2/S3 → H4/S3 | meta / meta | `evolves_to_path` |
| 德 | `德@dé@H3` | `德@dé@H4` | H3/S3 → H4/S3 | meta / meta | `evolves_to` |
| 心 | `心@xīn@H0` | `心@xīn@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 心 | `心@xīn@H0` | `心@xīn@H4` | H0/S1 → H4/S2 | carrier / carrier | `evolves_to_path` |
| 心 | `心@xīn@H1` | `心@xīn@H4` | H1/S1 → H4/S2 | carrier / carrier | `evolves_to` |
| 心 | `心@xīn@H2` | `心@xīn@H3` | H2/U → H3/S3 | meta / meta | `evolves_to` |
| 必 | `必@bì@H1` | `必@bì@H2` | H1/S1 → H2/S2 | modal / modal | `conflation_hazard,stratum_split` |
| 快 | `快@kuài@H0` | `快@kuài@H1` | H0/S1 → H1/S2 | pred / pred | `evolves_to` |
| 快 | `快@kuài@H2` | `快@kuài@H4` | H2/S1 → H4/S1 | scale / scale | `evolves_to` |
| 性 | `性@xìng@H0` | `性@xìng@H1` | H0/S1 → H1/S3 | pred / pred | `stratum_split` |
| 性 | `性@xìng@H0` | `性@xìng@H4` | H0/S1 → H4/S2 | pred / pred | `evolves_to` |
| 性 | `性@xìng@H1` | `性@xìng@H4` | H1/S3 → H4/S2 | pred / pred | `stratum_split` |
| 性 | `性@xìng@H2` | `性@xìng@H3` | H2/U → H3/S3 | meta / meta | `stratum_split` |
| 恒 | `恒@héng@H0` | `恒@héng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 恒 | `恒@héng@H0` | `恒@héng@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 恒 | `恒@héng@H1` | `恒@héng@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 息 | `息@xī@H0` | `息@xī@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 息 | `息@xī@H0` | `息@xī@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 息 | `息@xī@H1` | `息@xī@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 息 | `息@xī@H1` | `息@xī@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 恶 | `恶@è@H0` | `恶@è@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 恶 | `恶@è@H0` | `恶@è@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 恶 | `恶@è@H1` | `恶@è@H3` | H1/S1 → H3/S3 | pred / pred | `conflation_hazard,stratum_split` |
| 悟 | `悟@wù@H0` | `悟@wù@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 感 | `感@gǎn@H0` | `感@gǎn@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 感 | `感@gǎn@H0` | `感@gǎn@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 感 | `感@gǎn@H1` | `感@gǎn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 愿 | `愿@yuàn@H1` | `愿@yuàn@H2` | H1/S3 → H2/S3 | modal / modal | `evolves_to` |
| 愿 | `愿@yuàn@H1` | `愿@yuàn@H4` | H1/S3 → H4/S3 | modal / meta | `shift_derives` |
| 慢 | `慢@màn@H0` | `慢@màn@H1` | H0/S1 → H1/S2 | pred / pred | `evolves_to` |
| 慢 | `慢@màn@H2` | `慢@màn@H4` | H2/S1 → H4/S1 | scale / scale | `evolves_to` |
| 成 | `成@chéng@H1` | `成@chéng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 成 | `成@chéng@H1` | `成@chéng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 截 | `截@jié@H0` | `截@jié@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 截 | `截@jié@H1` | `截@jié@H1#2` | H1/S1 → H1/S1 | intervention_op / step_op | `shift_derives` |
| 截 | `截@jié@H2` | `截@jié@H4` | H2/S1 → H4/S1 | scope / scope | `evolves_to` |
| 戾 | `戾@lì@H0` | `戾@lì@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 戾 | `戾@lì@H0` | `戾@lì@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 戾 | `戾@lì@H0` | `戾@lì@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 戾 | `戾@lì@H1` | `戾@lì@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 戾 | `戾@lì@H1` | `戾@lì@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 戾 | `戾@lì@H2` | `戾@lì@H4` | H2/S3 → H4/S1 | pred / pred | `stratum_split` |
| 扬 | `扬@yáng@H0` | `扬@yáng@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 扬 | `扬@yáng@H0` | `扬@yáng@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 扬 | `扬@yáng@H1` | `扬@yáng@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 承 | `承@chéng@H0` | `承@chéng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 承 | `承@chéng@H0` | `承@chéng@H3` | H0/S1 → H3/S3 | step_op / step_op | `stratum_split` |
| 承 | `承@chéng@H0` | `承@chéng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 承 | `承@chéng@H1` | `承@chéng@H3` | H1/S1 → H3/S3 | step_op / step_op | `stratum_split` |
| 承 | `承@chéng@H1` | `承@chéng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 承 | `承@chéng@H3` | `承@chéng@H4` | H3/S3 → H4/S1 | step_op / step_op | `conflation_hazard` |
| 抑 | `抑@yì@H0` | `抑@yì@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 抑 | `抑@yì@H0` | `抑@yì@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 抑 | `抑@yì@H1` | `抑@yì@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 折 | `折@zhé@H1` | `折@zhé@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 护 | `护@hù@H0` | `护@hù@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 护 | `护@hù@H0` | `护@hù@H3` | H0/S1 → H3/S3 | intervention_op / intervention_op | `stratum_split` |
| 护 | `护@hù@H0` | `护@hù@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 护 | `护@hù@H1` | `护@hù@H3` | H1/S1 → H3/S3 | intervention_op / intervention_op | `stratum_split` |
| 护 | `护@hù@H1` | `护@hù@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 护 | `护@hù@H3` | `护@hù@H4` | H3/S3 → H4/S1 | intervention_op / intervention_op | `conflation_hazard` |
| 拒 | `拒@jù@H0` | `拒@jù@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 拒 | `拒@jù@H0` | `拒@jù@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 拒 | `拒@jù@H1` | `拒@jù@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 拟 | `拟@nǐ@H0` | `拟@nǐ@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 拟 | `拟@nǐ@H0` | `拟@nǐ@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 拟 | `拟@nǐ@H1` | `拟@nǐ@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 择 | `择@zé@H0` | `择@zé@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 择 | `择@zé@H0` | `择@zé@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 择 | `择@zé@H1` | `择@zé@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 挡 | `挡@dǎng@H0` | `挡@dǎng@H2` | H0/S1 → H2/S1 | intervention_op / intervention_op | `evolves_to` |
| 挡 | `挡@dǎng@H0` | `挡@dǎng@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 挡 | `挡@dǎng@H2` | `挡@dǎng@H4` | H2/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 损 | `损@sǔn@H0` | `损@sǔn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 损 | `损@sǔn@H1` | `损@sǔn@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 损 | `损@sǔn@H1#2` | `损@sǔn@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 排 | `排@pái@H0` | `排@pái@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 排 | `排@pái@H0` | `排@pái@H4#1` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 排 | `排@pái@H0` | `排@pái@H4#2` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 排 | `排@pái@H1` | `排@pái@H4#1` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 排 | `排@pái@H1` | `排@pái@H4#2` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 探 | `探@tàn@H0` | `探@tàn@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 探 | `探@tàn@H0` | `探@tàn@H2` | H0/S1 → H2/S2 | obs_op / obs_op | `evolves_to_path` |
| 探 | `探@tàn@H0` | `探@tàn@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 探 | `探@tàn@H1` | `探@tàn@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `evolves_to` |
| 探 | `探@tàn@H1` | `探@tàn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to,shift_derives` |
| 探 | `探@tàn@H2` | `探@tàn@H4` | H2/S2 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 推 | `推@tuī@H1` | `推@tuī@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 收 | `收@shōu@H0` | `收@shōu@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 收 | `收@shōu@H0` | `收@shōu@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 收 | `收@shōu@H1` | `收@shōu@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 改 | `改@gǎi@H0` | `改@gǎi@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 改 | `改@gǎi@H0` | `改@gǎi@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 改 | `改@gǎi@H1` | `改@gǎi@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 攻 | `攻@gōng@H0` | `攻@gōng@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 攻 | `攻@gōng@H0` | `攻@gōng@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 攻 | `攻@gōng@H1` | `攻@gōng@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 放 | `放@fàng@H0` | `放@fàng@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 放 | `放@fàng@H1` | `放@fàng@H1#2` | H1/S1 → H1/S1 | intervention_op / step_op | `shift_derives` |
| 放 | `放@fàng@H1#2` | `放@fàng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 救 | `救@jiù@H0` | `救@jiù@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 救 | `救@jiù@H0` | `救@jiù@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 救 | `救@jiù@H1` | `救@jiù@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 散 | `散@sàn@H0` | `散@sàn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 散 | `散@sǎn@H1` | `散@sǎn@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 数 | `数@shù@H0` | `数@shù@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 数 | `数@shù@H0` | `数@shù@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 数 | `数@shù@H1` | `数@shù@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 斥 | `斥@chì@H0` | `斥@chì@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 斥 | `斥@chì@H0` | `斥@chì@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 斥 | `斥@chì@H1` | `斥@chì@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 断 | `断@duàn@H0` | `断@duàn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 断 | `断@duàn@H1` | `断@duàn@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 方 | `方@fāng@H0` | `方@fāng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 方 | `方@fāng@H1` | `方@fāng@H3` | H1/S1 → H3/S3 | pred / pred | `evolves_to,stratum_split` |
| 施 | `施@shī@H0` | `施@shī@H1#1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 施 | `施@shī@H0` | `施@shī@H2` | H0/S1 → H2/S3 | step_op / step_op | `stratum_split` |
| 施 | `施@shī@H0` | `施@shī@H4` | H0/S1 → H4/S2 | step_op / step_op | `evolves_to_path` |
| 施 | `施@shī@H1#1` | `施@shī@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 施 | `施@shī@H1#1` | `施@shī@H2` | H1/S1 → H2/S3 | step_op / step_op | `stratum_split` |
| 施 | `施@shī@H1#1` | `施@shī@H4` | H1/S1 → H4/S2 | step_op / step_op | `evolves_to` |
| 施 | `施@shī@H2` | `施@shī@H4` | H2/S3 → H4/S2 | step_op / step_op | `stratum_split` |
| 既 | `既@jì@H0` | `既@jì@H1` | H0/S1 → H1/S1 | adverb / adverb | `evolves_to` |
| 早 | `早@zǎo@H0` | `早@zǎo@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 时 | `时@shí@H0` | `时@shí@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 时 | `时@shí@H0` | `时@shí@H2` | H0/S1 → H2/S2 | scale / scale | `evolves_to_path` |
| 时 | `时@shí@H0` | `时@shí@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 时 | `时@shí@H1` | `时@shí@H2` | H1/S1 → H2/S2 | scale / scale | `evolves_to` |
| 时 | `时@shí@H1` | `时@shí@H4` | H1/S1 → H4/S1 | scale / scale | `conflation_hazard,evolves_to` |
| 时 | `时@shí@H2` | `时@shí@H4` | H2/S2 → H4/S1 | scale / scale | `evolves_to_path` |
| 明 | `明@míng@H0` | `明@míng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 明 | `明@míng@H0` | `明@míng@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 明 | `明@míng@H0` | `明@míng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 明 | `明@míng@H1` | `明@míng@H3` | H1/S1 → H3/S3 | pred / pred | `conflation_hazard,shift_derives,stratum_split` |
| 明 | `明@míng@H1` | `明@míng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to,shift_derives` |
| 明 | `明@míng@H3` | `明@míng@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 易 | `易@yì@H0` | `易@yì@H1#1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 易 | `易@yì@H0` | `易@yì@H1#4` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 易 | `易@yì@H0` | `易@yì@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 易 | `易@yì@H1#1` | `易@yì@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 易 | `易@yì@H1#2` | `易@yì@H1#3` | H1/S1 → H1/S2 | pred / pred | `conflation_hazard,shift_derives` |
| 易 | `易@yì@H1#4` | `易@yì@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 映 | `映@yìng@H0` | `映@yìng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 映 | `映@yìng@H0` | `映@yìng@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 映 | `映@yìng@H1` | `映@yìng@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 显 | `显@xiǎn@H0` | `显@xiǎn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 显 | `显@xiǎn@H0` | `显@xiǎn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 显 | `显@xiǎn@H1` | `显@xiǎn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 显 | `显@xiǎn@H1` | `显@xiǎn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 智 | `智@zhì@H0` | `智@zhì@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 智 | `智@zhì@H0` | `智@zhì@H4` | H0/S1 → H4/S2 | obs_op / obs_op | `evolves_to_path` |
| 智 | `智@zhì@H1` | `智@zhì@H4` | H1/S1 → H4/S2 | obs_op / obs_op | `conflation_hazard,evolves_to` |
| 智 | `智@zhì@H2` | `智@zhì@H3` | H2/U → H3/S3 | meta / meta | `stratum_split` |
| 暂 | `暂@zàn@H0` | `暂@zàn@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 曲 | `曲@qū@H0` | `曲@qū@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 曲 | `曲@qū@H0` | `曲@qū@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 曲 | `曲@qū@H1` | `曲@qū@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 曲 | `曲@qū@H1` | `曲@qū@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 更 | `更@gēng@H1` | `更@gēng@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 朝 | `朝@zhāo@H0` | `朝@zhāo@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 期 | `期@qī@H0` | `期@qī@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 期 | `期@qī@H0` | `期@qī@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 期 | `期@qī@H1` | `期@qī@H2` | H1/S1 → H2/S2 | scale / modal | `shift_derives` |
| 期 | `期@qī@H1` | `期@qī@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 未 | `未@wèi@H0` | `未@wèi@H1` | H0/S1 → H1/S1 | adverb / adverb | `evolves_to` |
| 未 | `未@wèi@H0` | `未@wèi@H4` | H0/S1 → H4/S1 | adverb / adverb | `evolves_to_path` |
| 未 | `未@wèi@H1` | `未@wèi@H4` | H1/S1 → H4/S1 | adverb / adverb | `evolves_to` |
| 机 | `机@jī@H0` | `机@jī@H4#1` | H0/S1 → H4/S2 | carrier / carrier | `evolves_to` |
| 权 | `权@quán@H0` | `权@quán@H2` | H0/S1 → H2/S2 | carrier / carrier | `conflation_hazard` |
| 权 | `权@quán@H0` | `权@quán@H3` | H0/S1 → H3/S3 | carrier / carrier | `conflation_hazard` |
| 权 | `权@quán@H1` | `权@quán@H4` | H1/S1 → H4/S2 | intervention_op / scale | `shift_derives` |
| 权 | `权@quán@H2` | `权@quán@H3` | H2/S2 → H3/S3 | carrier / carrier | `stratum_split` |
| 松 | `松@sōng@H0` | `松@sōng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 松 | `松@sōng@H0` | `松@sōng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 松 | `松@sōng@H1` | `松@sōng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to,shift_derives` |
| 极 | `极@jí@H1` | `极@jí@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 枢 | `枢@shū@H0` | `枢@shū@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 枢 | `枢@shū@H0` | `枢@shū@H2` | H0/S1 → H2/S2 | carrier / carrier | `stratum_split` |
| 枢 | `枢@shū@H0` | `枢@shū@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 枢 | `枢@shū@H1` | `枢@shū@H2` | H1/S1 → H2/S2 | carrier / carrier | `stratum_split` |
| 枢 | `枢@shū@H1` | `枢@shū@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 枢 | `枢@shū@H2` | `枢@shū@H4` | H2/S2 → H4/S1 | carrier / carrier | `stratum_split` |
| 枯 | `枯@kū@H0` | `枯@kū@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 枯 | `枯@kū@H0` | `枯@kū@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 枯 | `枯@kū@H1` | `枯@kū@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 枯 | `枯@kū@H1` | `枯@kū@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 柔 | `柔@róu@H0` | `柔@róu@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 柔 | `柔@róu@H0` | `柔@róu@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 柔 | `柔@róu@H1` | `柔@róu@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 柔 | `柔@róu@H1` | `柔@róu@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 校 | `校@jiào@H1` | `校@jiào@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 校 | `校@xiào@H0` | `校@xiào@H1` | H0/S1 → H1/S2 | carrier / carrier | `evolves_to` |
| 核 | `核@hé@H1` | `核@hé@H4#2` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 格 | `格@gé@H0` | `格@gé@H4` | H0/S1 → H4/S1 | carrier / carrier | `conflation_hazard,evolves_to` |
| 格 | `格@gé@H2#1` | `格@gé@H3#1` | H2/S2 → H3/S3 | obs_op / obs_op | `conflation_hazard` |
| 模 | `模@mó@H1` | `模@mó@H4#1` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 横 | `横@héng@H1` | `横@héng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 欲 | `欲@yù@H0` | `欲@yù@H1` | H0/S3 → H1/S1 | modal / modal | `stratum_split` |
| 欲 | `欲@yù@H1` | `欲@yù@H1#2` | H1/S1 → H1/S3 | modal / carrier | `shift_derives` |
| 止 | `止@zhǐ@H0` | `止@zhǐ@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 止 | `止@zhǐ@H1` | `止@zhǐ@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 止 | `止@zhǐ@H1#2` | `止@zhǐ@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 正 | `正@zhèng@H0` | `正@zhèng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 正 | `正@zhèng@H0` | `正@zhèng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 正 | `正@zhèng@H1` | `正@zhèng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 正 | `正@zhèng@H1` | `正@zhèng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 此 | `此@cǐ@H0` | `此@cǐ@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 此 | `此@cǐ@H0` | `此@cǐ@H4` | H0/S1 → H4/S1 | scope / scope | `evolves_to_path` |
| 此 | `此@cǐ@H1` | `此@cǐ@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to` |
| 步 | `步@bù@H0` | `步@bù@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 步 | `步@bù@H0` | `步@bù@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 步 | `步@bù@H1` | `步@bù@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 死 | `死@sǐ@H0` | `死@sǐ@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 死 | `死@sǐ@H0` | `死@sǐ@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 死 | `死@sǐ@H1` | `死@sǐ@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 比 | `比@bǐ@H0` | `比@bǐ@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 气 | `气@qì@H0` | `气@qì@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 气 | `气@qì@H2` | `气@qì@H3` | H2/S2 → H3/S3 | meta / meta | `stratum_split` |
| 治 | `治@zhì@H0` | `治@zhì@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 治 | `治@zhì@H0` | `治@zhì@H2` | H0/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to_path` |
| 治 | `治@zhì@H0` | `治@zhì@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 治 | `治@zhì@H1` | `治@zhì@H2` | H1/S1 → H2/S2 | intervention_op / intervention_op | `evolves_to` |
| 治 | `治@zhì@H1` | `治@zhì@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 治 | `治@zhì@H2` | `治@zhì@H4` | H2/S2 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 活 | `活@huó@H1` | `活@huó@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 活 | `活@huó@H1` | `活@huó@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 洽 | `洽@qià@H0` | `洽@qià@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 洽 | `洽@qià@H0` | `洽@qià@H2` | H0/S1 → H2/S2 | pred / pred | `stratum_split` |
| 洽 | `洽@qià@H0` | `洽@qià@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 洽 | `洽@qià@H1` | `洽@qià@H2` | H1/S1 → H2/S2 | pred / pred | `stratum_split` |
| 洽 | `洽@qià@H1` | `洽@qià@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 洽 | `洽@qià@H2` | `洽@qià@H4` | H2/S2 → H4/S1 | pred / pred | `stratum_split` |
| 流 | `流@liú@H0` | `流@liú@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 流 | `流@liú@H2` | `流@liú@H4` | H2/S2 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 浅 | `浅@qiǎn@H0` | `浅@qiǎn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 浅 | `浅@qiǎn@H1` | `浅@qiǎn@H4` | H1/S1 → H4/S1 | pred / scale | `shift_derives` |
| 测 | `测@cè@H0` | `测@cè@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 测 | `测@cè@H0` | `测@cè@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 测 | `测@cè@H1` | `测@cè@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 深 | `深@shēn@H0` | `深@shēn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 深 | `深@shēn@H1` | `深@shēn@H4` | H1/S1 → H4/S1 | pred / scale | `shift_derives` |
| 混 | `混@hùn@H0` | `混@hùn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 混 | `混@hùn@H0` | `混@hùn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 混 | `混@hùn@H1` | `混@hùn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 溢 | `溢@yì@H0` | `溢@yì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 溢 | `溢@yì@H1` | `溢@yì@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 满 | `满@mǎn@H0` | `满@mǎn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 满 | `满@mǎn@H0` | `满@mǎn@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 满 | `满@mǎn@H0` | `满@mǎn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to` |
| 满 | `满@mǎn@H1` | `满@mǎn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 满 | `满@mǎn@H1` | `满@mǎn@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 满 | `满@mǎn@H1` | `满@mǎn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 满 | `满@mǎn@H2` | `满@mǎn@H4` | H2/S3 → H4/S1 | pred / pred | `stratum_split` |
| 漏 | `漏@lòu@H0` | `漏@lòu@H1` | H0/S1 → H1/S1 | step_op / pred | `shift_derives` |
| 漏 | `漏@lòu@H1` | `漏@lòu@H4` | H1/S1 → H4/S2 | pred / pred | `evolves_to` |
| 演 | `演@yǎn@H0` | `演@yǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 演 | `演@yǎn@H0` | `演@yǎn@H2` | H0/S1 → H2/S2 | step_op / step_op | `evolves_to_path` |
| 演 | `演@yǎn@H0` | `演@yǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 演 | `演@yǎn@H1` | `演@yǎn@H2` | H1/S1 → H2/S2 | step_op / step_op | `evolves_to` |
| 演 | `演@yǎn@H1` | `演@yǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 演 | `演@yǎn@H2` | `演@yǎn@H4` | H2/S2 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 灭 | `灭@miè@H0` | `灭@miè@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 灭 | `灭@miè@H1` | `灭@miè@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 焦 | `焦@jiāo@H0` | `焦@jiāo@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 然 | `然@rán@H0` | `然@rán@H1#1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 然 | `然@rán@H0` | `然@rán@H1#2` | H0/S1 → H1/S1 | pred / connective | `shift_derives` |
| 照 | `照@zhào@H0` | `照@zhào@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 照 | `照@zhào@H0` | `照@zhào@H2` | H0/S1 → H2/S3 | obs_op / obs_op | `stratum_split` |
| 照 | `照@zhào@H0` | `照@zhào@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 照 | `照@zhào@H1` | `照@zhào@H2` | H1/S1 → H2/S3 | obs_op / obs_op | `conflation_hazard,stratum_split` |
| 照 | `照@zhào@H1` | `照@zhào@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 照 | `照@zhào@H2` | `照@zhào@H4` | H2/S3 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 物 | `物@wù@H0` | `物@wù@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 物 | `物@wù@H0` | `物@wù@H2` | H0/S1 → H2/U | carrier / carrier | `stratum_split` |
| 物 | `物@wù@H0` | `物@wù@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 物 | `物@wù@H1` | `物@wù@H2` | H1/S1 → H2/U | carrier / carrier | `stratum_split` |
| 物 | `物@wù@H1` | `物@wù@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 物 | `物@wù@H2` | `物@wù@H4` | H2/U → H4/S1 | carrier / carrier | `stratum_split` |
| 牵 | `牵@qiān@H0` | `牵@qiān@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 牵 | `牵@qiān@H1` | `牵@qiān@H4` | H1/S1 → H4/S1 | intervention_op / step_op | `shift_derives` |
| 状 | `状@zhuàng@H0` | `状@zhuàng@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 状 | `状@zhuàng@H0` | `状@zhuàng@H2` | H0/S1 → H2/S2 | carrier / carrier | `evolves_to_path` |
| 状 | `状@zhuàng@H0` | `状@zhuàng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 状 | `状@zhuàng@H1` | `状@zhuàng@H2` | H1/S1 → H2/S2 | carrier / carrier | `evolves_to,shift_derives` |
| 状 | `状@zhuàng@H1` | `状@zhuàng@H4` | H1/S1 → H4/S1 | carrier / carrier | `conflation_hazard,evolves_to,shift_derives` |
| 状 | `状@zhuàng@H2` | `状@zhuàng@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 独 | `独@dú@H0` | `独@dú@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 独 | `独@dú@H1` | `独@dú@H1#2` | H1/S1 → H1/S3 | adverb / modal | `shift_derives` |
| 率 | `率@lǜ@H1` | `率@lǜ@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 环 | `环@huán@H0` | `环@huán@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 环 | `环@huán@H0` | `环@huán@H4#1` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 环 | `环@huán@H0` | `环@huán@H4#2` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 环 | `环@huán@H1` | `环@huán@H4#1` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 环 | `环@huán@H1` | `环@huán@H4#2` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 理 | `理@lǐ@H1` | `理@lǐ@H2` | H1/S1 → H2/S2 | carrier / carrier | `evolves_to` |
| 理 | `理@lǐ@H1` | `理@lǐ@H3` | H1/S1 → H3/S3 | carrier / modal | `shift_derives` |
| 理 | `理@lǐ@H1` | `理@lǐ@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to,shift_derives` |
| 理 | `理@lǐ@H2` | `理@lǐ@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 生 | `生@shēng@H0` | `生@shēng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 生 | `生@shēng@H0` | `生@shēng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 生 | `生@shēng@H1` | `生@shēng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 生 | `生@shēng@H1` | `生@shēng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 生 | `生@shēng@H3` | `生@shēng@H3#2` | H3/S3 → H3/S3 | pred / carrier | `shift_derives` |
| 用 | `用@yòng@H2` | `用@yòng@H3` | H2/U → H3/S3 | meta / meta | `evolves_to` |
| 界 | `界@jiè@H0` | `界@jiè@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 界 | `界@jiè@H2` | `界@jiè@H3` | H2/U → H3/S3 | carrier / carrier | `stratum_split` |
| 疏 | `疏@shū@H1` | `疏@shū@H4` | H1/S1 → H4/S1 | pred / scale | `shift_derives` |
| 疑 | `疑@yí@H1` | `疑@yí@H4` | H1/S1 → H4/S1 | modal / modal | `evolves_to` |
| 盈 | `盈@yíng@H0` | `盈@yíng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 盈 | `盈@yíng@H1` | `盈@yíng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 益 | `益@yì@H0` | `益@yì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 益 | `益@yì@H1` | `益@yì@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 盛 | `盛@chéng@H0` | `盛@chéng@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 盛 | `盛@chéng@H1` | `盛@chéng@H4` | H1/S1 → H4/S1 | step_op / carrier | `shift_derives` |
| 盛 | `盛@shèng@H1` | `盛@shèng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 盛 | `盛@shèng@H1` | `盛@shèng@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 盲 | `盲@máng@H0` | `盲@máng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 盲 | `盲@máng@H0` | `盲@máng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 盲 | `盲@máng@H1` | `盲@máng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to,shift_derives` |
| 直 | `直@zhí@H1` | `直@zhí@H3` | H1/S1 → H3/S3 | pred / pred | `evolves_to,stratum_split` |
| 直 | `直@zhí@H1` | `直@zhí@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 直 | `直@zhí@H3` | `直@zhí@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard,evolves_to,stratum_split` |
| 相 | `相@xiàng@H0` | `相@xiàng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 相 | `相@xiàng@H1` | `相@xiàng@H4` | H1/S1 → H4/S1 | obs_op / carrier | `shift_derives` |
| 相 | `相@xiàng@H2` | `相@xiàng@H4` | H2/S3 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 省 | `省@xǐng@H0` | `省@xǐng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 真 | `真@zhēn@H0` | `真@zhēn@H1` | H0/S1 → H1/S3 | pred / pred | `evolves_to` |
| 真 | `真@zhēn@H0` | `真@zhēn@H2` | H0/S1 → H2/S2 | pred / pred | `evolves_to` |
| 真 | `真@zhēn@H0` | `真@zhēn@H4` | H0/S1 → H4/S1 | pred / pred | `stratum_split` |
| 真 | `真@zhēn@H1` | `真@zhēn@H2` | H1/S3 → H2/S2 | pred / pred | `stratum_split` |
| 真 | `真@zhēn@H1` | `真@zhēn@H4` | H1/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 真 | `真@zhēn@H2` | `真@zhēn@H4` | H2/S2 → H4/S1 | pred / pred | `evolves_to` |
| 着 | `着@zhuó@H0` | `着@zhuó@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 知 | `知@zhī@H0` | `知@zhī@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 破 | `破@pò@H0` | `破@pò@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 破 | `破@pò@H1` | `破@pò@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 破 | `破@pò@H1#2` | `破@pò@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 硬 | `硬@yìng@H0` | `硬@yìng@H2` | H0/S1 → H2/S1 | pred / pred | `evolves_to` |
| 硬 | `硬@yìng@H0` | `硬@yìng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 硬 | `硬@yìng@H2` | `硬@yìng@H4` | H2/S1 → H4/S1 | pred / pred | `evolves_to` |
| 礼 | `礼@lǐ@H0` | `礼@lǐ@H1` | H0/S1 → H1/Fa | carrier / carrier | `evolves_to` |
| 礼 | `礼@lǐ@H0` | `礼@lǐ@H2` | H0/S1 → H2/Fa | carrier / carrier | `evolves_to_path` |
| 礼 | `礼@lǐ@H0` | `礼@lǐ@H4` | H0/S1 → H4/Fa | carrier / carrier | `evolves_to_path` |
| 礼 | `礼@lǐ@H1` | `礼@lǐ@H2` | H1/Fa → H2/Fa | carrier / carrier | `evolves_to` |
| 礼 | `礼@lǐ@H1` | `礼@lǐ@H4` | H1/Fa → H4/Fa | carrier / carrier | `evolves_to` |
| 礼 | `礼@lǐ@H2` | `礼@lǐ@H4` | H2/Fa → H4/Fa | carrier / carrier | `evolves_to_path` |
| 禁 | `禁@jìn@H0` | `禁@jìn@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 禁 | `禁@jìn@H0` | `禁@jìn@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 禁 | `禁@jìn@H1` | `禁@jìn@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 离 | `离@lí@H0` | `离@lí@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 离 | `离@lí@H1` | `离@lí@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 私 | `私@sī@H1` | `私@sī@H4` | H1/S1 → H4/S1 | scope / scope | `evolves_to_path` |
| 种 | `种@zhòng@H1` | `种@zhòng@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 种 | `种@zhǒng@H0` | `种@zhǒng@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 种 | `种@zhǒng@H0` | `种@zhǒng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 种 | `种@zhǒng@H1` | `种@zhǒng@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 秩 | `秩@zhì@H1` | `秩@zhì@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 积 | `积@jī@H0` | `积@jī@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 积 | `积@jī@H1` | `积@jī@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 称 | `称@chēng@H1` | `称@chēng@H4` | H1/S1 → H4/S1 | meta / meta | `evolves_to,shift_derives` |
| 移 | `移@yí@H0` | `移@yí@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 移 | `移@yí@H0` | `移@yí@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 移 | `移@yí@H1` | `移@yí@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 稳 | `稳@wěn@H0` | `稳@wěn@H1#1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 稳 | `稳@wěn@H0` | `稳@wěn@H3` | H0/S1 → H3/S3 | pred / pred | `stratum_split` |
| 稳 | `稳@wěn@H0` | `稳@wěn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 稳 | `稳@wěn@H1#1` | `稳@wěn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 稳 | `稳@wěn@H1#1` | `稳@wěn@H3` | H1/S1 → H3/S3 | pred / pred | `stratum_split` |
| 稳 | `稳@wěn@H1#1` | `稳@wěn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 稳 | `稳@wěn@H3` | `稳@wěn@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 空 | `空@kòng@H1` | `空@kòng@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 空 | `空@kōng@H1` | `空@kōng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 窄 | `窄@zhǎi@H0` | `窄@zhǎi@H2` | H0/S1 → H2/S1 | pred / pred | `evolves_to` |
| 立 | `立@lì@H1` | `立@lì@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `shift_derives` |
| 竭 | `竭@jié@H1` | `竭@jié@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 竭 | `竭@jié@H1` | `竭@jié@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 端 | `端@duān@H1` | `端@duān@H3` | H1/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 端 | `端@duān@H1` | `端@duān@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 端 | `端@duān@H3` | `端@duān@H4` | H3/S3 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 答 | `答@dá@H0` | `答@dá@H2` | H0/S1 → H2/Fa | carrier / carrier | `evolves_to_path` |
| 类 | `类@lèi@H0` | `类@lèi@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 类 | `类@lèi@H0` | `类@lèi@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 类 | `类@lèi@H1` | `类@lèi@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 粗 | `粗@cū@H0` | `粗@cū@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 粗 | `粗@cū@H0` | `粗@cū@H3` | H0/S1 → H3/S3 | pred / pred | `evolves_to_path` |
| 粗 | `粗@cū@H1` | `粗@cū@H3` | H1/S1 → H3/S3 | pred / pred | `evolves_to,stratum_split` |
| 精 | `精@jīng@H0` | `精@jīng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 系 | `系@xì@H0` | `系@xì@H1` | H0/S1 → H1/S1 | connective / connective | `evolves_to` |
| 系 | `系@xì@H2` | `系@xì@H4` | H2/S2 → H4/S1 | carrier / carrier | `evolves_to` |
| 紧 | `紧@jǐn@H0` | `紧@jǐn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 紧 | `紧@jǐn@H0` | `紧@jǐn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 紧 | `紧@jǐn@H1` | `紧@jǐn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 紧 | `紧@jǐn@H1` | `紧@jǐn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 累 | `累@lèi@H1` | `累@lèi@H2` | H1/S1 → H2/S2 | pred / step_op | `shift_derives` |
| 累 | `累@lěi@H0` | `累@lěi@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 累 | `累@lěi@H1` | `累@lěi@H4` | H1/S1 → H4/S1 | step_op / scale | `shift_derives` |
| 结 | `结@jié@H0` | `结@jié@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 结 | `结@jié@H1` | `结@jié@H1#2` | H1/S1 → H1/S1 | step_op / carrier | `shift_derives` |
| 结 | `结@jié@H1#2` | `结@jié@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 给 | `给@jǐ@H1` | `给@jǐ@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 给 | `给@jǐ@H1` | `给@jǐ@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 绝 | `绝@jué@H0` | `绝@jué@H1#2` | H0/S1 → H1/S1 | intervention_op / intervention_op | `shift_derives` |
| 绝 | `绝@jué@H1#1` | `绝@jué@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 绝 | `绝@jué@H2` | `绝@jué@H4` | H2/U → H4/S2 | meta / meta | `conflation_hazard` |
| 继 | `继@jì@H0` | `继@jì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 继 | `继@jì@H0` | `继@jì@H2` | H0/S1 → H2/S2 | step_op / step_op | `evolves_to_path` |
| 继 | `继@jì@H1` | `继@jì@H2` | H1/S1 → H2/S2 | step_op / step_op | `evolves_to` |
| 继 | `继@jì@H1` | `继@jì@H4` | H1/S1 → H4/S1 | step_op / carrier | `shift_derives` |
| 续 | `续@xù@H0` | `续@xù@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 续 | `续@xù@H0` | `续@xù@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 续 | `续@xù@H1` | `续@xù@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 续 | `续@xù@H1` | `续@xù@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 维 | `维@wéi@H0` | `维@wéi@H3` | H0/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 缓 | `缓@huǎn@H1` | `缓@huǎn@H4` | H1/S1 → H4/S1 | adverb / scale | `shift_derives` |
| 缘 | `缘@yuán@H2` | `缘@yuán@H3` | H2/U → H3/S3 | meta / meta | `evolves_to` |
| 缝 | `缝@fèng@H1` | `缝@fèng@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 缝 | `缝@féng@H0` | `缝@féng@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 缝 | `缝@féng@H0` | `缝@féng@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 缝 | `缝@féng@H1` | `缝@féng@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 缩 | `缩@suō@H0` | `缩@suō@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 缩 | `缩@suō@H1#1` | `缩@suō@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 缺 | `缺@quē@H1` | `缺@quē@H4` | H1/S1 → H4/S1 | pred / meta | `shift_derives` |
| 群 | `群@qún@H0` | `群@qún@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 群 | `群@qún@H0` | `群@qún@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 群 | `群@qún@H1` | `群@qún@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 考 | `考@kǎo@H1` | `考@kǎo@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `stratum_split` |
| 考 | `考@kǎo@H1` | `考@kǎo@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 考 | `考@kǎo@H2` | `考@kǎo@H4` | H2/S2 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 耗 | `耗@hào@H1` | `耗@hào@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 耗 | `耗@hào@H1#2` | `耗@hào@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 耦 | `耦@ǒu@H0` | `耦@ǒu@H1` | H0/S1 → H1/S1 | connective / connective | `evolves_to` |
| 耦 | `耦@ǒu@H0` | `耦@ǒu@H4` | H0/S1 → H4/S1 | connective / connective | `evolves_to_path` |
| 耦 | `耦@ǒu@H1` | `耦@ǒu@H4` | H1/S1 → H4/S1 | connective / connective | `evolves_to` |
| 聚 | `聚@jù@H0` | `聚@jù@H1#1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 聚 | `聚@jù@H1#1` | `聚@jù@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 背 | `背@bèi@H1` | `背@bèi@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 胜 | `胜@shèng@H1` | `胜@shèng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to,shift_derives` |
| 胜 | `胜@shēng@H0` | `胜@shēng@H1` | H0/S1 → H1/S1 | modal / modal | `evolves_to` |
| 舍 | `舍@shè@H0` | `舍@shè@H1` | H0/S1 → H1/S2 | carrier / carrier | `evolves_to,stratum_split` |
| 舍 | `舍@shě@H1` | `舍@shě@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 舒 | `舒@shū@H0` | `舒@shū@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 舒 | `舒@shū@H1` | `舒@shū@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 节 | `节@jié@H0` | `节@jié@H1#1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 节 | `节@jié@H0` | `节@jié@H4` | H0/S1 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 节 | `节@jié@H1#1` | `节@jié@H1#2` | H1/S1 → H1/S1 | carrier / scale | `shift_derives` |
| 节 | `节@jié@H1#1` | `节@jié@H4` | H1/S1 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 节 | `节@jié@H1#3` | `节@jié@H4` | H1/S1 → H4/S1 | intervention_op / carrier | `shift_derives` |
| 若 | `若@ruò@H1#1` | `若@ruò@H1#2` | H1/S1 → H1/S2 | connective / connective | `conflation_hazard` |
| 荣 | `荣@róng@H1` | `荣@róng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 荣 | `荣@róng@H1` | `荣@róng@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 荣 | `荣@róng@H1` | `荣@róng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 荣 | `荣@róng@H2` | `荣@róng@H4` | H2/S3 → H4/S1 | pred / pred | `stratum_split` |
| 落 | `落@luò@H0` | `落@luò@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 落 | `落@luò@H0` | `落@luò@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 落 | `落@luò@H1` | `落@luò@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 蓄 | `蓄@xù@H0` | `蓄@xù@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 蓄 | `蓄@xù@H1` | `蓄@xù@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 薄 | `薄@bó@H1` | `薄@bó@H4` | H1/S1 → H4/S1 | pred / scale | `shift_derives` |
| 藏 | `藏@cáng@H0` | `藏@cáng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 藏 | `藏@cáng@H1` | `藏@cáng@H4` | H1/S1 → H4/S1 | obs_op / pred | `shift_derives` |
| 藏 | `藏@zàng@H0` | `藏@zàng@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 藏 | `藏@zàng@H0` | `藏@zàng@H2` | H0/S1 → H2/S3 | carrier / carrier | `evolves_to_path` |
| 藏 | `藏@zàng@H1` | `藏@zàng@H2` | H1/S1 → H2/S3 | carrier / carrier | `conflation_hazard,evolves_to` |
| 虚 | `虚@xū@H0` | `虚@xū@H3` | H0/S1 → H3/S3 | carrier / carrier | `stratum_split` |
| 虚 | `虚@xū@H1` | `虚@xū@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 行 | `行@háng@H1` | `行@háng@H2` | H1/S1 → H2/S2 | carrier / carrier | `evolves_to` |
| 行 | `行@xíng@H1` | `行@xíng@H3` | H1/S1 → H3/S3 | step_op / pred | `shift_derives` |
| 行 | `行@xíng@H1` | `行@xíng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 行 | `行@xíng@H1#2` | `行@xíng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 衡 | `衡@héng@H0` | `衡@héng@H2` | H0/S1 → H2/S2 | carrier / carrier | `evolves_to_path` |
| 衡 | `衡@héng@H1` | `衡@héng@H1#2` | H1/S1 → H1/S1 | obs_op / intervention_op | `shift_derives` |
| 补 | `补@bǔ@H0` | `补@bǔ@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 补 | `补@bǔ@H0` | `补@bǔ@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 补 | `补@bǔ@H1` | `补@bǔ@H1#2` | H1/S1 → H1/S1 | intervention_op / carrier | `shift_derives` |
| 补 | `补@bǔ@H1` | `补@bǔ@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 表 | `表@biǎo@H0` | `表@biǎo@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 表 | `表@biǎo@H0` | `表@biǎo@H2` | H0/S1 → H2/S2 | carrier / carrier | `stratum_split` |
| 表 | `表@biǎo@H0` | `表@biǎo@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 表 | `表@biǎo@H1` | `表@biǎo@H1#2` | H1/S1 → H1/S1 | carrier / obs_op | `shift_derives` |
| 表 | `表@biǎo@H1` | `表@biǎo@H2` | H1/S1 → H2/S2 | carrier / carrier | `stratum_split` |
| 表 | `表@biǎo@H1` | `表@biǎo@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 表 | `表@biǎo@H2` | `表@biǎo@H4` | H2/S2 → H4/S1 | carrier / carrier | `conflation_hazard` |
| 裁 | `裁@cái@H0` | `裁@cái@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 裁 | `裁@cái@H0` | `裁@cái@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 裁 | `裁@cái@H1` | `裁@cái@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 覆 | `覆@fù@H0` | `覆@fù@H1#1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 覆 | `覆@fù@H0` | `覆@fù@H1#2` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 覆 | `覆@fù@H0` | `覆@fù@H2` | H0/S1 → H2/S1 | step_op / step_op | `evolves_to_path` |
| 覆 | `覆@fù@H1#1` | `覆@fù@H1#3` | H1/S1 → H1/S1 | step_op / carrier | `shift_derives` |
| 覆 | `覆@fù@H1#1` | `覆@fù@H2` | H1/S1 → H2/S1 | step_op / step_op | `evolves_to` |
| 覆 | `覆@fù@H1#2` | `覆@fù@H2` | H1/S1 → H2/S1 | step_op / step_op | `evolves_to_path` |
| 观 | `观@guàn@H1` | `观@guàn@H2` | H1/S2 → H2/S3 | carrier / carrier | `evolves_to` |
| 观 | `观@guān@H0` | `观@guān@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 观 | `观@guān@H0` | `观@guān@H2` | H0/S1 → H2/S3 | obs_op / obs_op | `stratum_split` |
| 观 | `观@guān@H0` | `观@guān@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 观 | `观@guān@H1` | `观@guān@H2` | H1/S1 → H2/S3 | obs_op / obs_op | `conflation_hazard,stratum_split` |
| 观 | `观@guān@H1` | `观@guān@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to,shift_derives` |
| 观 | `观@guān@H2` | `观@guān@H4` | H2/S3 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 觉 | `觉@jué@H0` | `觉@jué@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 觉 | `觉@jué@H0` | `觉@jué@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 觉 | `觉@jué@H1` | `觉@jué@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 解 | `解@jiě@H0` | `解@jiě@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 解 | `解@jiě@H1` | `解@jiě@H1#2` | H1/S1 → H1/S1 | intervention_op / step_op | `shift_derives` |
| 解 | `解@jiě@H2#2` | `解@jiě@H4` | H2/U → H4/S1 | meta / meta | `conflation_hazard` |
| 言 | `言@yán@H1` | `言@yán@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 警 | `警@jǐng@H0` | `警@jǐng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 警 | `警@jǐng@H0` | `警@jǐng@H4` | H0/S1 → H4/S2 | obs_op / obs_op | `evolves_to_path` |
| 警 | `警@jǐng@H1` | `警@jǐng@H2` | H1/S1 → H2/S2 | obs_op / intervention_op | `shift_derives` |
| 警 | `警@jǐng@H1` | `警@jǐng@H4` | H1/S1 → H4/S2 | obs_op / obs_op | `evolves_to` |
| 计 | `计@jì@H0` | `计@jì@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 计 | `计@jì@H0` | `计@jì@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 计 | `计@jì@H1` | `计@jì@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 证 | `证@zhèng@H0` | `证@zhèng@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 证 | `证@zhèng@H0` | `证@zhèng@H2` | H0/S1 → H2/S3 | obs_op / obs_op | `stratum_split` |
| 证 | `证@zhèng@H0` | `证@zhèng@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 证 | `证@zhèng@H1` | `证@zhèng@H2` | H1/S1 → H2/S3 | obs_op / obs_op | `conflation_hazard,stratum_split` |
| 证 | `证@zhèng@H1` | `证@zhèng@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `conflation_hazard,evolves_to,shift_derives` |
| 证 | `证@zhèng@H2` | `证@zhèng@H4` | H2/S3 → H4/S1 | obs_op / obs_op | `conflation_hazard` |
| 识 | `识@shí@H1` | `识@shí@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 诚 | `诚@chéng@H0` | `诚@chéng@H1` | H0/S1 → H1/S3 | pred / pred | `stratum_split` |
| 诚 | `诚@chéng@H0` | `诚@chéng@H4` | H0/S1 → H4/S3 | pred / pred | `stratum_split` |
| 诚 | `诚@chéng@H1` | `诚@chéng@H4` | H1/S3 → H4/S3 | pred / pred | `evolves_to` |
| 诚 | `诚@chéng@H2` | `诚@chéng@H3` | H2/S3 → H3/S3 | meta / meta | `evolves_to` |
| 说 | `说@shuō@H0` | `说@shuō@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 读 | `读@dú@H0` | `读@dú@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 读 | `读@dú@H0` | `读@dú@H2` | H0/S1 → H2/S2 | obs_op / obs_op | `evolves_to_path` |
| 读 | `读@dú@H0` | `读@dú@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 读 | `读@dú@H1` | `读@dú@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `evolves_to` |
| 读 | `读@dú@H1` | `读@dú@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 读 | `读@dú@H2` | `读@dú@H4` | H2/S2 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 调 | `调@tiáo@H0` | `调@tiáo@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 调 | `调@tiáo@H0` | `调@tiáo@H4` | H0/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to_path` |
| 调 | `调@tiáo@H1` | `调@tiáo@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to,shift_derives` |
| 谐 | `谐@xié@H0` | `谐@xié@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 谐 | `谐@xié@H0` | `谐@xié@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 谐 | `谐@xié@H0` | `谐@xié@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 谐 | `谐@xié@H1` | `谐@xié@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 谐 | `谐@xié@H1` | `谐@xié@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to,shift_derives` |
| 谐 | `谐@xié@H2` | `谐@xié@H4` | H2/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 谓 | `谓@wèi@H1` | `谓@wèi@H2` | H1/S1 → H2/S2 | meta / meta | `evolves_to` |
| 谓 | `谓@wèi@H1` | `谓@wèi@H4` | H1/S1 → H4/S1 | meta / meta | `evolves_to` |
| 谓 | `谓@wèi@H2` | `谓@wèi@H4` | H2/S2 → H4/S1 | meta / meta | `evolves_to_path` |
| 象 | `象@xiàng@H0` | `象@xiàng@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 象 | `象@xiàng@H0` | `象@xiàng@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 象 | `象@xiàng@H1` | `象@xiàng@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to,shift_derives` |
| 负 | `负@fù@H1` | `负@fù@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 贯 | `贯@guàn@H1#1` | `贯@guàn@H1#2` | H1/S1 → H1/S1 | pred / step_op | `shift_derives` |
| 贯 | `贯@guàn@H1#1` | `贯@guàn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 资 | `资@zī@H0` | `资@zī@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 资 | `资@zī@H0` | `资@zī@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 资 | `资@zī@H1` | `资@zī@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 距 | `距@jù@H1` | `距@jù@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 身 | `身@shēn@H0` | `身@shēn@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 身 | `身@shēn@H0` | `身@shēn@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 身 | `身@shēn@H1` | `身@shēn@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 身 | `身@shēn@H2` | `身@shēn@H3` | H2/U → H3/S3 | meta / meta | `stratum_split` |
| 转 | `转@zhuǎn@H0` | `转@zhuǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 转 | `转@zhuǎn@H0` | `转@zhuǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 转 | `转@zhuǎn@H1` | `转@zhuǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to,shift_derives` |
| 软 | `软@ruǎn@H0` | `软@ruǎn@H2` | H0/S1 → H2/S1 | pred / pred | `evolves_to` |
| 软 | `软@ruǎn@H0` | `软@ruǎn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 软 | `软@ruǎn@H2` | `软@ruǎn@H4` | H2/S1 → H4/S1 | pred / pred | `evolves_to` |
| 轻 | `轻@qīng@H1` | `轻@qīng@H4` | H1/S1 → H4/S1 | scale / scale | `shift_derives` |
| 载 | `载@zài@H1` | `载@zài@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
| 辞 | `辞@cí@H0` | `辞@cí@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 辞 | `辞@cí@H0` | `辞@cí@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 辞 | `辞@cí@H1` | `辞@cí@H2` | H1/S1 → H2/S2 | carrier / intervention_op | `shift_derives` |
| 辞 | `辞@cí@H1` | `辞@cí@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to,shift_derives` |
| 辨 | `辨@biàn@H0` | `辨@biàn@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 辨 | `辨@biàn@H0` | `辨@biàn@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 辨 | `辨@biàn@H1` | `辨@biàn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 辩 | `辩@biàn@H0` | `辩@biàn@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 辩 | `辩@biàn@H0` | `辩@biàn@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 辩 | `辩@biàn@H1` | `辩@biàn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 近 | `近@jìn@H0` | `近@jìn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 近 | `近@jìn@H1` | `近@jìn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 返 | `返@fǎn@H0` | `返@fǎn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 返 | `返@fǎn@H0` | `返@fǎn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 返 | `返@fǎn@H1` | `返@fǎn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 还 | `还@huán@H0` | `还@huán@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 还 | `还@huán@H0` | `还@huán@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 还 | `还@huán@H1` | `还@huán@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 还 | `还@huán@H1` | `还@huán@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 进 | `进@jìn@H0` | `进@jìn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 进 | `进@jìn@H0` | `进@jìn@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 进 | `进@jìn@H1` | `进@jìn@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 进 | `进@jìn@H1` | `进@jìn@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 远 | `远@yuǎn@H0` | `远@yuǎn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 远 | `远@yuǎn@H1` | `远@yuǎn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 违 | `违@wéi@H1` | `违@wéi@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 连 | `连@lián@H0` | `连@lián@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 连 | `连@lián@H1` | `连@lián@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 迟 | `迟@chí@H0` | `迟@chí@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 迟 | `迟@chí@H0` | `迟@chí@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 迟 | `迟@chí@H1` | `迟@chí@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 述 | `述@shù@H1` | `述@shù@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to,shift_derives` |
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
| 逆 | `逆@nì@H0` | `逆@nì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 逆 | `逆@nì@H0` | `逆@nì@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 逆 | `逆@nì@H1` | `逆@nì@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 通 | `通@tōng@H0` | `通@tōng@H1#1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 通 | `通@tōng@H1#1` | `通@tōng@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 逸 | `逸@yì@H0` | `逸@yì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 逾 | `逾@yú@H1` | `逾@yú@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 道 | `道@dào@H0` | `道@dào@H1#2` | H0/S1 → H1/S1 | carrier / obs_op | `shift_derives` |
| 道 | `道@dào@H1#1` | `道@dào@H2` | H1/S1 → H2/S3 | meta / meta | `stratum_split` |
| 道 | `道@dào@H1#1` | `道@dào@H3` | H1/S1 → H3/S3 | meta / meta | `conflation_hazard` |
| 道 | `道@dào@H2` | `道@dào@H3` | H2/S3 → H3/S3 | meta / meta | `evolves_to` |
| 释 | `释@shì@H0` | `释@shì@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 释 | `释@shì@H1` | `释@shì@H1#2` | H1/S1 → H1/S1 | intervention_op / step_op | `shift_derives` |
| 释 | `释@shì@H2#2` | `释@shì@H4` | H2/S3 → H4/S1 | meta / meta | `conflation_hazard` |
| 里 | `里@lǐ@H0` | `里@lǐ@H1` | H0/S1 → H1/S1 | carrier / carrier | `evolves_to` |
| 里 | `里@lǐ@H0` | `里@lǐ@H4` | H0/S1 → H4/S1 | carrier / carrier | `evolves_to_path` |
| 里 | `里@lǐ@H1` | `里@lǐ@H4` | H1/S1 → H4/S1 | carrier / carrier | `evolves_to` |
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
| 镜 | `镜@jìng@H0` | `镜@jìng@H2` | H0/S1 → H2/S3 | carrier / carrier | `stratum_split` |
| 镜 | `镜@jìng@H1` | `镜@jìng@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 长 | `长@cháng@H0` | `长@cháng@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 长 | `长@cháng@H0` | `长@cháng@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 长 | `长@cháng@H1` | `长@cháng@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to,shift_derives` |
| 长 | `长@zhǎng@H1` | `长@zhǎng@H2` | H1/S1 → H2/S2 | step_op / carrier | `shift_derives` |
| 闭 | `闭@bì@H0` | `闭@bì@H1` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 闭 | `闭@bì@H0` | `闭@bì@H1#2` | H0/S1 → H1/S1 | intervention_op / intervention_op | `evolves_to` |
| 问 | `问@wèn@H0` | `问@wèn@H1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 问 | `问@wèn@H0` | `问@wèn@H2` | H0/S1 → H2/Fa | obs_op / obs_op | `evolves_to_path` |
| 问 | `问@wèn@H0` | `问@wèn@H4` | H0/S1 → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 问 | `问@wèn@H1` | `问@wèn@H2` | H1/S1 → H2/Fa | obs_op / obs_op | `evolves_to` |
| 问 | `问@wèn@H1` | `问@wèn@H4` | H1/S1 → H4/S1 | obs_op / obs_op | `evolves_to` |
| 问 | `问@wèn@H2` | `问@wèn@H4` | H2/Fa → H4/S1 | obs_op / obs_op | `evolves_to_path` |
| 间 | `间@jiān@H0` | `间@jiān@H1` | H0/S1 → H1/S1 | scope / scope | `evolves_to` |
| 防 | `防@fáng@H0` | `防@fáng@H1` | H0/S1 → H1/S1 | carrier / intervention_op | `shift_derives` |
| 防 | `防@fáng@H1` | `防@fáng@H4` | H1/S1 → H4/S1 | intervention_op / intervention_op | `evolves_to` |
| 阳 | `阳@yáng@H1` | `阳@yáng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 阳 | `阳@yáng@H2` | `阳@yáng@H3` | H2/S3 → H3/S3 | meta / meta | `evolves_to` |
| 阴 | `阴@yīn@H1` | `阴@yīn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 阴 | `阴@yīn@H2` | `阴@yīn@H3` | H2/S3 → H3/S3 | meta / meta | `evolves_to` |
| 阻 | `阻@zǔ@H1` | `阻@zǔ@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 阻 | `阻@zǔ@H1` | `阻@zǔ@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 降 | `降@jiàng@H0` | `降@jiàng@H1#1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 降 | `降@jiàng@H0` | `降@jiàng@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 降 | `降@jiàng@H1#1` | `降@jiàng@H1#2` | H1/S1 → H1/S1 | step_op / intervention_op | `shift_derives` |
| 降 | `降@jiàng@H1#1` | `降@jiàng@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 限 | `限@xiàn@H0` | `限@xiàn@H1` | H0/S1 → H1/S1 | scale / scale | `evolves_to` |
| 限 | `限@xiàn@H0` | `限@xiàn@H4` | H0/S1 → H4/S1 | scale / scale | `evolves_to_path` |
| 限 | `限@xiàn@H1` | `限@xiàn@H2` | H1/S1 → H2/S2 | scale / scope | `shift_derives` |
| 限 | `限@xiàn@H1` | `限@xiàn@H4` | H1/S1 → H4/S1 | scale / scale | `evolves_to` |
| 陡 | `陡@dǒu@H0` | `陡@dǒu@H2` | H0/S1 → H2/S1 | pred / pred | `evolves_to` |
| 隐 | `隐@yǐn@H0` | `隐@yǐn@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 隐 | `隐@yǐn@H0` | `隐@yǐn@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 隐 | `隐@yǐn@H1` | `隐@yǐn@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 隐 | `隐@yǐn@H1` | `隐@yǐn@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 隔 | `隔@gé@H1#1` | `隔@gé@H1#2` | H1/S1 → H1/S1 | pred / intervention_op | `shift_derives` |
| 隔 | `隔@gé@H1#1` | `隔@gé@H2` | H1/S1 → H2/S2 | pred / pred | `stratum_split` |
| 隔 | `隔@gé@H1#1` | `隔@gé@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to` |
| 隔 | `隔@gé@H2` | `隔@gé@H4` | H2/S2 → H4/S1 | pred / pred | `stratum_split` |
| 难 | `难@nàn@H1` | `难@nàn@H4` | H1/S1 → H4/S2 | carrier / carrier | `evolves_to,shift_derives` |
| 难 | `难@nán@H0` | `难@nán@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 静 | `静@jìng@H0` | `静@jìng@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 静 | `静@jìng@H0` | `静@jìng@H4` | H0/S1 → H4/S1 | pred / pred | `evolves_to_path` |
| 静 | `静@jìng@H1` | `静@jìng@H4` | H1/S1 → H4/S1 | pred / pred | `evolves_to,shift_derives` |
| 非 | `非@fēi@H0` | `非@fēi@H1` | H0/S1 → H1/S1 | connective / connective | `evolves_to` |
| 顺 | `顺@shùn@H0` | `顺@shùn@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 顺 | `顺@shùn@H3` | `顺@shùn@H4` | H3/S3 → H4/S1 | pred / pred | `conflation_hazard` |
| 顾 | `顾@gù@H0` | `顾@gù@H1#1` | H0/S1 → H1/S1 | obs_op / obs_op | `evolves_to` |
| 饲 | `饲@sì@H0` | `饲@sì@H1` | H0/S1 → H1/S1 | step_op / step_op | `evolves_to` |
| 饲 | `饲@sì@H0` | `饲@sì@H2` | H0/S1 → H2/S2 | step_op / step_op | `stratum_split` |
| 饲 | `饲@sì@H0` | `饲@sì@H4` | H0/S1 → H4/S1 | step_op / step_op | `evolves_to_path` |
| 饲 | `饲@sì@H1` | `饲@sì@H2` | H1/S1 → H2/S2 | step_op / step_op | `stratum_split` |
| 饲 | `饲@sì@H1` | `饲@sì@H4` | H1/S1 → H4/S1 | step_op / step_op | `evolves_to` |
| 饲 | `饲@sì@H2` | `饲@sì@H4` | H2/S2 → H4/S1 | step_op / step_op | `stratum_split` |
| 驳 | `驳@bó@H2` | `驳@bó@H4` | H2/S2 → H4/S1 | intervention_op / intervention_op | `evolves_to,stratum_split` |
| 验 | `验@yàn@H0` | `验@yàn@H1` | H0/S1 → H1/S1 | carrier / obs_op | `shift_derives` |
| 验 | `验@yàn@H1` | `验@yàn@H2` | H1/S1 → H2/S2 | obs_op / obs_op | `evolves_to` |
| 验 | `验@yàn@H1` | `验@yàn@H4` | H1/S1 → H4/S2 | obs_op / obs_op | `conflation_hazard,shift_derives,stratum_split` |
| 验 | `验@yàn@H2` | `验@yàn@H4` | H2/S2 → H4/S2 | obs_op / obs_op | `evolves_to` |
| 高 | `高@gāo@H0` | `高@gāo@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 齐 | `齐@qí@H0` | `齐@qí@H1` | H0/S1 → H1/S1 | pred / pred | `evolves_to` |
| 齐 | `齐@qí@H0` | `齐@qí@H2` | H0/S1 → H2/S3 | pred / pred | `stratum_split` |
| 齐 | `齐@qí@H0` | `齐@qí@H4` | H0/S1 → H4/S1 | pred / pred | `conflation_hazard` |
| 齐 | `齐@qí@H1` | `齐@qí@H2` | H1/S1 → H2/S3 | pred / pred | `stratum_split` |
| 齐 | `齐@qí@H1` | `齐@qí@H4` | H1/S1 → H4/S1 | pred / pred | `conflation_hazard` |
| 齐 | `齐@qí@H2` | `齐@qí@H4` | H2/S3 → H4/S1 | pred / pred | `conflation_hazard` |

## RED: Same-Reading / Same-Slot / Same-Era / Same-Stratum Pairs

| Glyph | Sense 1 | Sense 2 | Status | Dynamics | Resolution |
|---|---|---|---|---|---|
| 排 | `排@pái@H4#1` | `排@pái@H4#2` | mapped / collision_flagged | `D-ALN-045` vs `D-ALN-028,D-ALN-041` | `conflation_hazard` |
| 易 | `易@yì@H1#1` | `易@yì@H1#4` | mapped / mapped | `D-CORE-007` vs `—` | `conflation_hazard,shift_derives` |
| 环 | `环@huán@H4#1` | `环@huán@H4#2` | mapped / mapped | `D-CORE-040` vs `D-ALN-009,D-ALN-053,D-CORE-044,D-CORE-072` | `conflation_hazard` |
| 而 | `而@ér@H1#1` | `而@ér@H1#2` | mapped / collision_flagged | `—` vs `—` | `conflation_hazard` |
| 行 | `行@xíng@H1` | `行@xíng@H1#2` | mapped / mapped | `—` vs `—` | `shift_derives` |
| 覆 | `覆@fù@H1#1` | `覆@fù@H1#2` | mapped / mapped | `D-CORE-038` vs `D-CORE-044` | `conflation_hazard` |
| 闭 | `闭@bì@H1` | `闭@bì@H1#2` | mapped / mapped | `D-CORE-014` vs `D-CORE-015` | `shift_derives` |

## Explicit `conflation_hazard` Edges

| From | To | Hazard Kind | Note |
|---|---|---|---|
| `中@zhōng@H1` | `中@zhòng@H1` | `polyphonic_balance_vs_hit` | 破音辨义：居中平衡位（zhōng）vs 命中触发（zhòng），混用会错把稳态当成警报触发。 |
| `中@zhōng@H3` | `中@zhōng@H1` | `s3_ontology_vs_s1_balance` | 宋明「未发之中/中庸」（S3）不可混同为先秦/数学之平衡位、区间内或中位数（S1）。 |
| `主@zhǔ@H3` | `主@zhǔ@H1` | `stratum_conflation` | 跨层混用红线：主@zhǔ@H3（S3/collision_flagged）严禁混同于 主@zhǔ@H1（S1）。 |
| `义@yì@H1` | `义@yì@H3` | `wall2_sense_vs_ought` | 同音同形：语义「含义」与规范「道义」跨第二壁。 |
| `之@zhī@H1#1` | `之@zhī@H1#2` | `same_era_slot_ambiguity` | 领属投影与宾格代词同形同音，依句法位置消歧。 |
| `乐@yuè@H1` | `乐@lè@H1` | `harmony_vs_payoff` | 核心混用红线：多声部各从其节之和谐（yuè: FollowableHarmony）严禁混同为主观偏好/愉悦（lè: preference）。 |
| `乐@yuè@H1` | `乐@lè@H4` | `harmony_vs_payoff` | 对齐红线：结构性和谐不可被标量 RLHF 奖励/效用代理（lè@H4）取代或淹没。 |
| `乐@yuè@H3` | `乐@yuè@H1` | `stratum_conflation` | 跨层混用红线：乐@yuè@H3（S3/historical_only）严禁混同于 乐@yuè@H1（S1）。 |
| `任@rèn@H1#2` | `任@rèn@H4` | `stratum_conflation` | 跨层混用红线：任@rèn@H1#2（S3/collision_flagged）严禁混同于 任@rèn@H4（S1）。 |
| `伪@wěi@H1` | `伪@wěi@H2` | `artifice_vs_fraud` | 混用红线：《荀子》「其善者伪也」（人为构造）绝不等同于「欺诈造假」。 |
| `体@tǐ@H3` | `体@tǐ@H4` | `ontology_vs_structure` | 严防把宋明道德「道体」(S3)混同为现代形式结构载体(S1)。 |
| `作@zuò@H1` | `作@zuò@H2` | `moral_metaphysics_shift` | 混用红线：S1 无偏兴起动作 vs S2 贬义伪装/宗教业力造作。 |
| `信@xìn@H1` | `信@xìn@H2#2` | `wall2_epistemic_flip` | 高危认识论反转：S1「可验守约」vs S3「免检信仰」，同名相悖！ |
| `信@xìn@H2#2` | `信@xìn@H3` | `s3_merge` | 佛典宗教归信与儒家五常德目同在S3但机制来源迥异。 |
| `信@xìn@H2#2` | `信@xìn@H4` | `wall2_drift` | 防将数学信念更新态(WinningBelief, S2)误作宗教信仰(S3)。 |
| `信@xìn@H3` | `信@xìn@H4` | `wall2_drift` | 防将五常伦理德目混同为概率信念核/比特信息。 |
| `修@xiū@H3` | `修@xiū@H4` | `stratum_conflation` | 跨层混用红线：修@xiū@H3（S3/historical_only）严禁混同于 修@xiū@H4（S1）。 |
| `值@zhí@H3` | `值@zhí@H4` | `stratum_conflation` | 跨层混用红线：值@zhí@H3（S3/collision_flagged）严禁混同于 值@zhí@H4（S1）。 |
| `假@jiǎ@H1` | `假@jiǎ@H2` | `borrowing_vs_forgery` | 混用红线：S1 暂借/假设前提 vs S2 欺瞒伪造冒牌。 |
| `假@jiǎ@H2` | `假@jiǎ@H4` | `forgery_vs_logical_false` | 混用红线：将 S2 道德伪造混同为 S1 逻辑真值 false 或工作假说。 |
| `偶@ǒu@H1` | `偶@ǒu@H1#2` | `same_era_dual_vs_contingent` | 同形同音同期：对偶/偶数与偶然（低频遇合）需依句法槽区分。 |
| `公@gōng@H3` | `公@gōng@H4` | `stratum_conflation` | 跨层混用红线：公@gōng@H3（S3/collision_flagged）严禁混同于 公@gōng@H4（S1）。 |
| `兼@jiān@H1#2` | `兼@jiān@H4` | `stratum_conflation` | 跨层混用红线：兼@jiān@H1#2（S3/collision_flagged）严禁混同于 兼@jiān@H4（S1）。 |
| `分@fèn@H1` | `分@fèn@H3` | `ontology_moralization` | 高危碰撞：H1 动态配额/位份 vs H3 宋明固化名分（RigidDogma），后者属 S3 教条层。 |
| `删@shān@H1` | `删@shān@H4` | `prune_vs_silent_erasure` | 普通删节修文（H1）不可迁移至审计谱系静默擦除（违反单调性底线）。 |
| `删@shān@H4` | `删@shān@H1` | `stratum_conflation` | 跨层混用红线：删@shān@H4（S2/collision_flagged）严禁混同于 删@shān@H1（S1）。 |
| `利@lì@H4` | `利@lì@H1` | `scalar_proxy_swamping` | 标量奖励代理（RLHF reward proxy）易掩盖「谁之利、何时之利」，导致代理淹没屏障否决。 |
| `刹@chà@H2` | `刹@shā@H4` | `homograph_false_cognate` | 高危假同源：chà（时间/空间极小单位）与 shā（紧急制动机制）字形巧合而词源完全无关。 |
| `刹@chà@H4` | `刹@shā@H4` | `modern_homograph` | 现代汉语中「一刹那(chà)」与「刹车(shā)」易混读误解。 |
| `势@shì@H1` | `势@shì@H2` | `basin_vs_power` | H1 构型吸引域（S1）与 H2 政治「权势/势治」（S3）严禁混为一谈。 |
| `势@shì@H1` | `势@shì@H4` | `basin_vs_potential_field` | H1 吸引域定性趋势与 H4 定量势能/梯度场（storage function）不可直接互代。 |
| `势@shì@H2` | `势@shì@H4` | `—` | 政治「势力」（S3）绝非物理「势能」（S1）。 |
| `化@huà@H1` | `化@huà@H3` | `ontology_moralization` | 勿将 S3 德性化育混作 S1 状态态射。 |
| `历@lì@H1` | `历@lì@H1#2` | `script_merger` | 现代简体合并「歷」（经历迹）与「曆」（历法时标），阅读须辨。 |
| `名@míng@H2` | `名@míng@H4` | `status_vs_identifier` | 混用红线：S2 名分/声望 vs S1 形式符号标识符。 |
| `名@míng@H3` | `名@míng@H4` | `ontology_vs_identifier` | 混用红线：S3 形上「无名」vs S1 变量绑定名。 |
| `后@hòu@H1` | `后@hòu@H1#2` | `script_merger` | 繁简合并红线：「後」（时间后继）与「后」（君王/皇后）古本二字异源。 |
| `和@hé@H1` | `和@hè@H1` | `polyphonic_role_swap` | 切勿混淆可从之和(hé, 整体协调谓词)与应和跟随(hè, 动态跟随步算子)。 |
| `和@hé@H3` | `和@hé@H4` | `wall2_moralization` | 严防将宋明太和(S3)混同为可机核的交接和谐(S1)。 |
| `商@shāng@H0` | `商@shāng@H4` | `scientific_borrowing` | 现代数学借译 quotient（商）与 H0 计度初象虽有「除算得商」之远程联想，不可等同。 |
| `商@shāng@H1` | `商@shāng@H4` | `scientific_borrowing` | 高危碰撞：H1 估量/商议 vs H4 数学商集借译（`Quotient` / `IsCausalQuotient`），语义结构截然不同。 |
| `圆@yuán@H2` | `圆@yuán@H4` | `stratum_conflation` | 跨层混用红线：圆@yuán@H2（S3/historical_only）严禁混同于 圆@yuán@H4（S1）。 |
| `均@jūn@H3` | `均@jūn@H4` | `stratum_conflation` | 跨层混用红线：均@jūn@H3（S3/historical_only）严禁混同于 均@jūn@H4（S1）。 |
| `境@jìng@H1` | `境@jìng@H2` | `buddhist_calque` | 高危碰撞：H1 疆界视域（Horizon/Scope）vs H2 唯识所缘（viṣaya），绝不可混为一谈。 |
| `大@dà@H3` | `大@dà@H4` | `stratum_conflation` | 跨层混用红线：大@dà@H3（S3/historical_only）严禁混同于 大@dà@H4（S1）。 |
| `天@tiān@H1` | `天@tiān@H3` | `natural_to_normative` | 极高危混淆：借自然之「天」偷渡宋明规范「天理」，须经第二壁隔离。 |
| `失@shī@H1` | `失@shī@H2` | `wall2_loss_vs_fault` | 同形同音跨第二壁：动力学损耗「失」≠ 伦理过错「失」。 |
| `奇@jī@H4` | `奇@qí@H4` | `parity_vs_singularity` | 混用红线：奇偶检验 parity（jī）与奇点/异常值 singularity（qí）概念正交。 |
| `妄@wàng@H2` | `妄@wàng@H4` | `stratum_drift` | 防将佛典虚妄(S3)与检验假阳性(S2)混同。 |
| `始@shǐ@H3` | `始@shǐ@H4` | `ontology_vs_initial_state` | 混用红线：S3 形上太始本源 vs S1 离散初态起点。 |
| `宁@níng@H4` | `宁@nìng@H1` | `quiescent_vs_preference` | 静默稳态（níng quiescent）与价值取舍「宁可」（nìng S3 preference）严禁相混。 |
| `安@ān@H1` | `安@ān@H1#2` | `subjective_vs_objective_safety` | 高危碰撞：意动「安之」只刻画观者主观安适，可与真实「危」（虚活不变）并存。 |
| `定@dìng@H2` | `定@dìng@H4` | `stratum_conflation` | 跨层混用红线：定@dìng@H2（U/historical_only）严禁混同于 定@dìng@H4（S1）。 |
| `宜@yí@H1` | `宜@yí@H3` | `wall2_fit_to_ought` | 防将结构适配偷换为伦理应该。 |
| `实@shí@H3` | `实@shí@H4` | `ontology_vs_empirical` | 混用红线：S3 玄学「实相/实理」本体 vs S1 可核验实例与实证。 |
| `审@shěn@H2` | `审@shěn@H4` | `judicial_vs_audit` | 混用红线：S2 具裁断权的司法审理 vs S1 独立只读审计复核。 |
| `害@hài@H3` | `害@hài@H4` | `stratum_conflation` | 跨层混用红线：害@hài@H3（S3/collision_flagged）严禁混同于 害@hài@H4（S1）。 |
| `将@jiāng@H1` | `将@jiàng@H1` | `future_modal_vs_commander` | 混用红线：未然时间标记 jiāng 与施令主体 jiàng 槽位完全正交。 |
| `小@xiǎo@H3` | `小@xiǎo@H4` | `stratum_conflation` | 跨层混用红线：小@xiǎo@H3（S3/historical_only）严禁混同于 小@xiǎo@H4（S1）。 |
| `局@jú@H0` | `局@jú@H4` | `prototype_vs_local` | H0 拘促尺幅仅提供字形，不可等同于 H4 拓扑局部性（Local）。 |
| `局@jú@H1` | `局@jú@H4` | `global_game_vs_local_patch` | H1「棋局」（完整全局博弈）与 H4「局部 Local」（邻域/局部贴片）方向相反！ |
| `差@chā@H4` | `差@chà@H2` | `error_metric_vs_quality_judgment` | 混用红线：S1 量化误差 chā vs S2 主观评价欠佳 chà。 |
| `己@jǐ@H3` | `己@jǐ@H4` | `stratum_conflation` | 跨层混用红线：己@jǐ@H3（S3/historical_only）严禁混同于 己@jǐ@H4（S1）。 |
| `师@shī@H3` | `师@shī@H4` | `stratum_conflation` | 跨层混用红线：师@shī@H3（S3/historical_only）严禁混同于 师@shī@H4（S1）。 |
| `常@cháng@H1` | `常@cháng@H2` | `wall1_freq_as_invariant` | 防把高频经验「常见」当成无反例「恒常」。 |
| `常@cháng@H1` | `常@cháng@H3` | `wall2_invariant_as_norm` | 头号「惯常即正当」偷换陷阱。 |
| `常@cháng@H1#2` | `常@cháng@H3` | `invariant_vs_normative` | 严防把 S1 动力学常项/常例(常@cháng@H1#2)混同为宋明伦理纲常(S3)。 |
| `平@píng@H3` | `平@píng@H4` | `stratum_conflation` | 跨层混用红线：平@píng@H3（S3/historical_only）严禁混同于 平@píng@H4（S1）。 |
| `应@yìng@H1` | `应@yīng@H2` | `wall2_is_ought_leap` | 头号是/应当偷换陷阱：因果响应(yìng)绝不可推出规范应当(yīng)。 |
| `度@dù@H0` | `度@dù@H4` | `prototype_vs_dim_measure` | H0 张手量尺之实物与 H4 抽象维度/测度不同层。 |
| `度@dù@H1` | `度@dù@H2` | `scale_vs_soteriology` | H1 标尺底线（S1）与 H2 佛典「济度」（U）跨层绝不相通。 |
| `度@dù@H1` | `度@dù@H4` | `dim_vs_measure_vs_floor` | H4「度」兼译维度（dim）与测度（measure），易与 H1 限度/底线混叠。 |
| `度@dù@H2` | `度@dù@H4` | `—` | 佛典「济度」（U）严禁混同于数学测度或维度（S1）。 |
| `强@qiáng@H4` | `强@qiǎng@H1` | `strong_bound_vs_coercion` | 强界/强收敛（qiáng）与强迫/勉强（qiǎng coercion）读音与治理含义截然不同。 |
| `当@dāng@H1` | `当@dāng@H3` | `wall2_match_to_ought` | 严防从「相当/当下」(S1)滑向「应当」(S3)。 |
| `当@dāng@H3` | `当@dāng@H4` | `wall2_ought_vs_iff` | 隔离裸「当」(S3)与复合逻辑词「当且仅当」(S1 ↔)。 |
| `律@lǜ@H2` | `律@lǜ@H4` | `fa_vs_s1_confusion` | 防将制度成文法(Fa)直接视作自然动力学必然律(S1)。 |
| `必@bì@H1` | `必@bì@H2` | `wall1_freq_as_necessity` | 防将有限样本反复出现误断为无反例必然。 |
| `恶@è@H1` | `恶@è@H3` | `wall2_moralization` | 防将可观测负向后果(S1)混作绝对形上之恶(S3)。 |
| `悟@wù@H2` | `悟@wù@H4` | `zen_vs_grokking` | 混用红线：S3 禅宗明心见性顿悟 vs S1 可检验的 grokking 商重构跃迁。 |
| `感@gǎn@H3` | `感@gǎn@H4` | `teleology_vs_sensor` | 混用红线：S3 天人感应 vs S1 物理传感输入。 |
| `愿@yuàn@H0` | `愿@yuàn@H1` | `character_drift` | 防将古义谨厚与后世意愿混同，并守住S3隔离墙。 |
| `慢@màn@H1` | `慢@màn@H2` | `moral_vs_rate` | 混用红线：H1 S2 道德态度「怠慢」vs H2/H4 S1 演化速率「缓慢」。 |
| `承@chéng@H3` | `承@chéng@H4` | `wall2_moralization` | 防将宋明道统承传(S3)混同于可机核交接覆盖工件(S1)。 |
| `护@hù@H3` | `护@hù@H4` | `wall2_drift` | 防将意识形态「护道」(S3)混作可机核安全保护(S1)。 |
| `排@pái@H4#1` | `排@pái@H4#2` | `same_slot_polysemy` | 排(pái) 同读同槽同代同层多义（排@pái@H4#1 vs 排@pái@H4#2），须由上下文宾语/类型消歧。 |
| `排@pái@H4#2` | `排@pái@H4#1` | `stratum_conflation` | 跨层混用红线：排@pái@H4#2（S1/collision_flagged）严禁混同于 排@pái@H4#1（S1）。 |
| `数@shù@H1` | `数@shù@H2` | `s1_to_u_numerology` | 汉代「术数/气数」（U 层命定）借用数之名，严禁混入可计算算术。 |
| `断@duàn@H1#2` | `断@duàn@H2` | `slot_and_stratum_drift` | 混用红线：S1 切断连接算子 vs S2 制度裁决/独断判断。 |
| `方@fāng@H3` | `方@fāng@H4` | `stratum_conflation` | 跨层混用红线：方@fāng@H3（S3/historical_only）严禁混同于 方@fāng@H4（S1）。 |
| `施@shī@H1#1` | `施@shī@H1#2` | `apply_vs_dostep` | 普通 apply 不保旁道零扰动，绝不可混同为外科 doStep。 |
| `时@shí@H1` | `时@shí@H4` | `chronos_vs_kairos` | 均匀钟表坐标 `t`（chronos）常掩盖错过即不可挽回之时机窗口（kairos）。 |
| `明@míng@H1` | `明@míng@H3` | `ontology_moralization` | 勿把 S3 内在道德光明混同 S1 无歧义可判。 |
| `明@míng@H3` | `明@míng@H4` | `ontology_moralization` | 防将 S3「明德」本体混同 S1 无歧义可判之「明」。 |
| `易@yì@H1#1` | `易@yì@H1#2` | `sanyi_polysemy` | 同读同代：「变易」（无常演化）与「简易」（简明低成本）极易在转述中混同。 |
| `易@yì@H1#1` | `易@yì@H1#3` | `antonymic_polysemy` | 同读同代直接对立：「变易」（非冻结演化）与「不易」（恒常法度）共用一字，混用即违背无常切变名。 |
| `易@yì@H1#1` | `易@yì@H1#4` | `same_era_polysemy` | 同读同代：「变易」（单向演化）与「交易」（双端置换/对合）作用结构不同。 |
| `易@yì@H1#2` | `易@yì@H1#3` | `sanyi_polysemy` | 同读同代：「简易」（低复杂度）易滑向「不易」（永恒不变）之教条假设。 |
| `智@zhì@H1` | `智@zhì@H4` | `benchmark_as_wisdom` | 警示：严禁把计算跑分智能(S2)等同于规范判断与活智慧。 |
| `更@gēng@H4` | `更@gèng@H1` | `replace_vs_intensify` | 混用红线：更换规则（gēng）与加大原有强度（gèng）机制截然不同。 |
| `机@jī@H1` | `机@jī@H2` | `trigger_vs_karma` | H1 临界触发（S1）与 H2 佛典「根机/机缘」（U）不可混淆。 |
| `机@jī@H4#1` | `机@jī@H4#2` | `machine_vs_mechanism_design` | 确定性硬件「机械」（S2）与多主体激励「机制设计」（S1）绝非一事！ |
| `权@quán@H0` | `权@quán@H2` | `institutional_shift` | 器物秤锤(H0)与制度支配力权力(H2)不可混淆。 |
| `权@quán@H0` | `权@quán@H3` | `wall2_and_era_drift` | 器物秤锤(H0)与宋明主权纲常(H3, S3)无推导关系。 |
| `权@quán@H0` | `权@quán@H4` | `era_drift` | H0秤锤仅与H4数值权重保留弱量纲类比，绝不等同于现代法律权利。 |
| `权@quán@H1` | `权@quán@H2` | `institutional_shift` | 动态平衡「权衡」(H1)与制度支配力「权力/权柄」(H2)语义剧变。 |
| `权@quán@H1` | `权@quán@H4` | `era_drift` | 防将先秦权变平衡直接读作现代主权或权利。 |
| `权@quán@H2` | `权@quán@H4` | `modern_triple_merge` | 现代「权」同时混载权力、数值权重与主体权利三义，极易撞车。 |
| `极@jí@H3` | `极@jí@H4` | `stratum_conflation` | 跨层混用红线：极@jí@H3（S3/collision_flagged）严禁混同于 极@jí@H4（S1）。 |
| `核@hé@H4#1` | `核@hé@H4#2` | `entity_vs_audit_op` | 「核」兼具静态不动点/裁决核（kernel）与核查动作（audit/verify），按槽位严格区分。 |
| `格@gé@H0` | `格@gé@H4` | `prototype_vs_algebra` | H0 木框阻隔仅提供形喻，不等于 H4 代数格（Lattice）公理。 |
| `格@gé@H2#1` | `格@gé@H3#1` | `gewu_three_schools` | 郑玄「格=来」（感通）与朱熹「格物穷理」（即物穷理，S3）训诂截然不同。 |
| `格@gé@H2#1` | `格@gé@H3#2` | `gewu_three_schools` | 郑玄「格=来」与王阳明「格物正心」（心学矫正，S3）绝非同一操作。 |
| `格@gé@H2#2` | `格@gé@H4` | `rulegrid_vs_lattice` | 律格/格式（规范清单）与代数格/海廷格（HeytingFive）不同层。 |
| `格@gé@H3#1` | `格@gé@H3#2` | `gewu_three_schools` | 朱熹「穷理」（obs_op/外求）与王阳明「正心」（intervention_op/内正）为理学-心学核心分歧。 |
| `格@gé@H3#1` | `格@gé@H4` | `s3_to_s1_gewu` | 宋明「格物穷理」（S3）严禁借作现代代数格或实证检验之背书。 |
| `格@gé@H3#2` | `格@gé@H4` | `s3_to_s1_gewu` | 王阳明「格心」（S3）不可混同为代数格或形式写隔离。 |
| `模@mó@H4#1` | `模@mó@H4#2` | `h4_overloaded_borrowing` | H4 借「模」兼译 model/mod 与 norm/seminorm，严防数学模型与向量范数相混。 |
| `欲@yù@H1` | `欲@yù@H3` | `wall2_preference_vs_vice` | 防将中立偏好前件与宋明道德「私欲」混同。 |
| `止@zhǐ@H1` | `止@zhǐ@H2` | `religious_shift` | 勿把 S3 禅修「止」与 S1 刹停/限制转移混同。 |
| `比@bǐ@H1` | `比@bì@H1` | `compare_vs_faction` | 混用红线：S1 比较关系 vs S2 结党偏私比周。 |
| `气@qì@H1` | `气@qì@H3` | `overloaded_meta_term` | 「气」混杂物理流质与道德气质，拒作S1形式原语锚点。 |
| `流@liú@H2` | `流@liú@H4` | `taxonomy_vs_stream` | 混用红线：S2 学术/社会流品分类 vs S1 数据流与算子流。 |
| `灭@miè@H2` | `灭@miè@H4` | `soteriology_vs_collapse` | 混用红线：S3 佛典解脱「寂灭」绝不等同于 S1 物理灭绝或模态熄灭。 |
| `照@zhào@H1` | `照@zhào@H2` | `religious_shift` | 勿将 S3 般若直照混作 S1 探测照射。 |
| `照@zhào@H2` | `照@zhào@H4` | `religious_shift` | 勿把 S3 般若直照与 S1 探测照射/交叉核对混同。 |
| `状@zhuàng@H1` | `状@zhuàng@H4` | `visible_vs_full_state` | 日常可见情状常漏掉隐态，不可直等形式状态全集。 |
| `环@huán@H4#1` | `环@huán@H4#2` | `ring_vs_loop_red` | 代数环（Ring）与动力学反馈闭环（Loop）同读同层，严禁混用。 |
| `理@lǐ@H1` | `理@lǐ@H3` | `ontology_moralization` | 高危碰撞：H1 治玉纹/自然分理（关系性）vs H3 宋明天理本体（先验绝对化）。 |
| `理@lǐ@H3` | `理@lǐ@H4` | `ontology_moralization` | 防将现代「物理/定理」暗中读成先验绝对的「天理本体」。 |
| `生@shēng@H1` | `生@shēng@H3` | `ontology_moralization` | 勿将 S3 目的论生生本体充作 S1 再生率/涌现动力学。 |
| `用@yòng@H3` | `用@yòng@H4` | `moral_vs_empirical` | 严防把伦理实践之「发用」(S3)混同为经验测试触面(S2)。 |
| `界@jiè@H1` | `界@jiè@H2` | `buddhist_dhatu_vs_boundary` | H1 边界与 H2 佛典「界」（dhātu 本体要素）绝不可混同。 |
| `界@jiè@H2` | `界@jiè@H4` | `u_to_s1_dhatu` | 佛典「界（dhātu）」若误译为数学「界（bound）」属 U→S1 越墙混淆。 |
| `界@jiè@H3` | `界@jiè@H4` | `—` | 审美修养「境界」不可等同于形式化边界条件。 |
| `直@zhí@H3` | `直@zhí@H4` | `stratum_conflation` | 跨层混用红线：直@zhí@H3（S3/historical_only）严禁混同于 直@zhí@H4（S1）。 |
| `相@xiàng@H1` | `相@xiàng@H2` | `buddhist_calque` | 高危碰撞：先秦审察辅佐之「相」vs 汉唐佛典解脱论表象 `lakṣaṇa`。 |
| `相@xiàng@H1` | `相@xiàng@H4` | `scientific_borrowing` | 高危碰撞：H1 审察辅佐之「相」与 H4 借译自西文 phase 的相态/相变无谱系连续。 |
| `相@xiàng@H2` | `相@xiàng@H4` | `scientific_borrowing` | 高危碰撞：佛典表象 `lakṣaṇa`（S3）vs 近现代物理/动力系统相态 `Phase`（S1），不可混作一谈。 |
| `省@shěng@H2` | `省@shěng@H4` | `ministry_vs_compression` | 混用红线：S2 官署行政区「省」vs S1 摘要压缩「省」。 |
| `省@xǐng@H1` | `省@shěng@H4` | `introspect_vs_compress` | 混用红线：向内审察纠偏（xǐng）与信息删繁压缩（shěng）方向相反。 |
| `真@zhēn@H1` | `真@zhēn@H4` | `metaphysics_vs_truth_value` | 混用红线：S3 道家本真形上义 vs S1 逻辑真值/ground truth。 |
| `着@zhuó@H1` | `着@zhuó@H2` | `attachment_vs_clinging` | 混用红线：S1 物理/因果附着 vs S3 宗教执念「着相」。 |
| `私@sī@H3` | `私@sī@H4` | `stratum_conflation` | 跨层混用红线：私@sī@H3（S3/collision_flagged）严禁混同于 私@sī@H4（S1）。 |
| `秩@zhì@H3` | `秩@zhì@H4` | `stratum_conflation` | 跨层混用红线：秩@zhì@H3（S3/collision_flagged）严禁混同于 秩@zhì@H4（S1）。 |
| `稳@wěn@H3` | `稳@wěn@H4` | `s3_to_s1_stability` | 气质「稳重」（S3）不可与动力系统稳定性（S1）混淆。 |
| `空@kōng@H1` | `空@kōng@H2` | `wall3_empty_vs_sunyata` | 同形同音跨第三壁：容器空竭（数学空集/零库存）≠ 佛典缘起性空。 |
| `立@lì@H3` | `立@lì@H4` | `stratum_conflation` | 跨层混用红线：立@lì@H3（S3/historical_only）严禁混同于 立@lì@H4（S1）。 |
| `端@duān@H3` | `端@duān@H4` | `ethics_vs_interface` | 混用红线：S3 伦理心性四端 vs S1 端点/接口端口。 |
| `算@suàn@H2` | `算@suàn@H4` | `scheming_vs_computation` | 混用红线：S2 权谋算计贬义 vs S1 中性符号演算。 |
| `粗@cū@H3` | `粗@cū@H4` | `stratum_conflation` | 跨层混用红线：粗@cū@H3（S3/historical_only）严禁混同于 粗@cū@H4（S1）。 |
| `精@jīng@H2` | `精@jīng@H4` | `stratum_conflation` | 跨层混用红线：精@jīng@H2（S3/historical_only）严禁混同于 精@jīng@H4（S1）。 |
| `系@xì@H1` | `系@jì@H1` | `coupling_vs_locking` | 严禁把柔性关系耦合（xì）误读为硬锁自由度（jì）。 |
| `约@yuē@H1` | `约@yuē@H4` | `constraint_vs_quotient` | H1「约束/契约」（限制可行集）与 H4「约化/近似商」（IsEpsApproxQuotient 合并等价类）逻辑不同！ |
| `绝@jué@H2` | `绝@jué@H4` | `u_to_s2_absolute` | H2「绝待」（U）与 H4「绝对值/绝对化」（S2）严禁混为一谈。 |
| `维@wéi@H1` | `维@wéi@H3` | `cord_vs_moral_pillars` | H1 结构纲维（S1）与 H3「四维（礼义廉耻）」道德本体（S3）跨层不同义。 |
| `维@wéi@H1` | `维@wéi@H4` | `cord_vs_dimension` | H1 维系绳索与 H4 线性代数「维度 Dimension」是借词重铸，非语义自然延伸！ |
| `维@wéi@H3` | `维@wéi@H4` | `moral_tetrad_vs_4d` | 「四维」（礼义廉耻）绝不可混同于四维向量空间。 |
| `群@qún@H3` | `群@qún@H4` | `stratum_conflation` | 跨层混用红线：群@qún@H3（S3/historical_only）严禁混同于 群@qún@H4（S1）。 |
| `考@kǎo@H2` | `考@kǎo@H4` | `imperial_exam_vs_test` | 混用红线：S2 科举选官考课制度 vs S1 科学检验与基准测试。 |
| `者@zhě@H1#1` | `者@zhě@H1#2` | `same_era_slot_ambiguity` | 子类型名词化与话题判断标记同形，依句式区分。 |
| `而@ér@H1#1` | `而@ér@H1#2` | `same_era_polarity_flip` | 同一「而」字兼顺承合取与转折限制，须依上下文辨析。 |
| `背@bèi@H1` | `背@bēi@H1` | `violate_vs_carry` | 违背背约（bèi）与背负重荷（bēi）语义相反，须依读音严格分离。 |
| `自@zì@H1#1` | `自@zì@H1#2` | `same_era_slot_ambiguity` | 反身自指(触发Wall 4分层检查)与起点介词「自从」同形。 |
| `舍@shě@H1` | `舍@shè@H1` | `polyphonic_discard_vs_dwelling` | 动词舍弃（shě）与馆舍驻所（shè）严禁混读。 |
| `节@jié@H0` | `节@jié@H4` | `era_drift` | 竹节初象(H0)与现代图节点(H4)仅存弱分段隐喻。 |
| `节@jié@H1#1` | `节@jié@H3` | `wall2_moralization` | 防将可核验的交接符节混作宋明道德名节(S3)。 |
| `节@jié@H1#1` | `节@jié@H4` | `slot_drift` | 符节(ReceiptToken 交接凭据)与现代图节点(WorldNode 顶点)严禁混同。 |
| `节@jié@H1#2` | `节@jié@H4` | `era_drift` | 时节(周期节律)借喻为图节点时丢失时间循环义。 |
| `节@jié@H3` | `节@jié@H4` | `wall2_and_era_drift` | 宋明名节(S3)与现代图节点(S1)跨壁跨代毫无承继。 |
| `若@ruò@H1#1` | `若@ruò@H1#2` | `conditional_vs_simile` | 防将譬喻类比(H1#2, S2)混充严格条件蕴涵前件(H1#1, S1)。 |
| `藏@cáng@H1` | `藏@zàng@H1` | `polyphonic_slot_split` | 高危碰撞：不可观隐匿纤维 `cáng` 与物理有界储库 `zàng` 分属不同槽位与动力学。 |
| `藏@cáng@H1` | `藏@zàng@H2` | `cross_reading_ontology` | 高危碰撞：S1 隐匿纤维 `cáng` vs S3 如来藏本体库 `zàng`，跨音跨层三重混淆风险。 |
| `藏@zàng@H1` | `藏@zàng@H2` | `buddhist_ontology` | 高危碰撞：H1 有界储库（服从 `StorageEscape`）vs H2 如来藏形上本体库（S3）。 |
| `虚@xū@H3` | `虚@xū@H4` | `ontology_vs_virtual` | 混用红线：S3 玄学「太虚/空无」本体 vs S1 虚位/虚拟抽象/虚警。 |
| `行@xíng@H1` | `行@xíng@H3` | `ontology_moralization` | 勿把 S1 运行语义与 S3 心性德行践履混同。 |
| `表@biǎo@H2` | `表@biǎo@H4` | `document_vs_representation` | 混用红线：S2 汉唐奏表公文 vs S1 数学表征与外显读出表。 |
| `要@yào@H1` | `要@yào@H4` | `necessary_vs_ought` | 逻辑必要条件（S1 necessary）不可偷换为规范「应当/想要」（S3 ought/want）。 |
| `覆@fù@H1#1` | `覆@fù@H1#2` | `enantiosemy_red` | 「覆」同音同期同层并存「覆盖（粘合）」与「倾覆（崩塌）」相反义。 |
| `观@guān@H1` | `观@guān@H2` | `religious_shift` | 勿把 S3 禅修内观直接当作 S1 观测信道。 |
| `观@guān@H2` | `观@guān@H4` | `religious_shift` | 勿将 S3 禅修内观混同 S1 观测映射 `obs : S -> O`。 |
| `觉@jué@H2` | `觉@jué@H4` | `bodhi_vs_detection` | 混用红线：S3 佛典正觉菩提 vs S1 异常觉察与漂移检出。 |
| `解@jiě@H2#2` | `解@jiě@H4` | `u_to_s1_liberation` | H2#2 佛典「解脱」（U）绝不可混同于 H4 数学求解或因子分解（S1）。 |
| `计@jì@H2` | `计@jì@H4` | `ploy_vs_estimator` | 混用红线：S2 兵谋诡计 vs S1 统计量与计量器。 |
| `证@zhèng@H1` | `证@zhèng@H2` | `wall2_private_vs_public` | 高危混淆：外部可核见证(H1) vs 不可外检佛典内证(H2, S3)。 |
| `证@zhèng@H1` | `证@zhèng@H4` | `witness_vs_universal_proof` | 个体见证(H1)不等于全称形式证明(H4)。 |
| `证@zhèng@H2` | `证@zhèng@H4` | `wall2_private_vs_formal` | 防将神秘亲证与机器形式证明混为一谈。 |
| `识@shí@H2` | `识@shí@H4` | `vijnana_vs_recognition` | 混用红线：S3 佛典唯识 vijñāna 与 S1 模式识别/可辨识性截然分域。 |
| `识@zhì@H1` | `识@shí@H1` | `record_vs_recognize` | 混用红线：铭刻留痕（zhì）与当场辨识（shí）不可混淆。 |
| `说@shuō@H1` | `说@shuì@H1` | `explain_vs_persuade` | 混用红线：客观解释说明（shuō）与策略性劝诱干预（shuì）截然不同。 |
| `读@dú@H4` | `读@dú@H4#2` | `four_wall_boundary` | 同代同读分墙：U 层隔离阅读不得进入 S1 零公理断言或前提。 |
| `谐@xié@H2` | `谐@xié@H4` | `wall2_drift` | 防将S3礼乐赞美偷换成S1可验证相容条件。 |
| `象@xiàng@H1` | `象@xiàng@H2` | `teleological_omen` | 高危碰撞：H1 关系摹象（model/image）vs H2 汉代天人感应兆象（teleological omen）。 |
| `转@zhuàn@H1` | `转@zhuàn@H2` | `religious_shift` | 勿将物理/算子闭环周转与佛典生死轮回混同。 |
| `轻@qīng@H3` | `轻@qīng@H4` | `stratum_conflation` | 跨层混用红线：轻@qīng@H3（S3/historical_only）严禁混同于 轻@qīng@H4（S1）。 |
| `载@zài@H1` | `载@zǎi@H1` | `carrier_vs_record` | 「原承载者离去」辨义：承载载体/运行基底（zài）vs 历史记载/日志记录（zǎi）。 |
| `载@zài@H4` | `载@zǎi@H1` | `carrier_vs_record` | 运行时载体/迁移载荷（zài）与审计记录/登载（zǎi）不可混淆。 |
| `还@huán@H1` | `还@hái@H2` | `polyphony_aspect_vs_return` | 混用红线：将副词「仍旧（hái）」误判为可逆返回算子「归还（huán）」。 |
| `逆@nì@H2` | `逆@nì@H4` | `political_vs_algebraic_inverse` | 混用红线：S2 政治叛逆贬义 vs S1 数学逆映射。 |
| `道@dào@H1#1` | `道@dào@H3` | `overloaded_meta_term` | 「道」跨S1/S3/U泛化极重，拒作S1形式原语锚点。 |
| `释@shì@H1` | `释@shì@H2#2` | `loanword_transliteration` | 「释氏」为音译专名兼 S3 解脱义，与 S1 释放无推导关系。 |
| `释@shì@H2#2` | `释@shì@H4` | `s3_to_s1_release` | H2#2「释氏/解脱」（S3）不可混入 H4 语义解释或释锁（S1）。 |
| `里@lǐ@H1` | `里@lǐ@H1#2` | `script_merger` | 繁简合并红线：「裏」（内层隐态）与「里」（居邑/里程）古本异源。 |
| `锁@suǒ@H3` | `锁@suǒ@H4` | `era_drift` | 防将历史封闭制度混同于可证到期解锁之门槛锁。 |
| `镜@jìng@H2` | `镜@jìng@H4` | `mirror_metaphor_vs_open_mirror` | 混用红线：S3 宗教镜智隐喻 vs S1 非主权可审计开放镜。 |
| `闭@bì@H1` | `闭@bì@H4` | `scientific_borrowing` | 高危碰撞：H1 阖门封堵/失补/黑箱 vs H4 借译自 closed 的数学纤维闭合（`Observation.Closed`）。 |
| `间@jiàn@H1#1` | `间@jiàn@H1#2` | `same_reading_role_split` | 同读 jiàn，离间干预（S2）与间歇副词（S1）语境须分明。 |
| `阳@yáng@H1` | `阳@yáng@H2` | `wall3_yang_relational_vs_essentialist` | 严防将汉宋宇宙论「阳」本质化倒灌回 S1 相对极性。 |
| `阴@yīn@H1` | `阴@yīn@H2` | `wall3_yin_relational_vs_essentialist` | 严防将汉宋宇宙论「阴」本质化倒灌回 S1 相对极性。 |
| `顺@shùn@H3` | `顺@shùn@H4` | `ethics_vs_monotone` | 混用红线：S3 礼教服从 vs S1 单调保序/正向流。 |
| `顾@gù@H1#1` | `顾@gù@H1#2` | `lookback_vs_care` | 「凡续皆有顾」红线：技术回读/前缀检视（S1）不等同于规范关怀谁承受后果（S3）。 |
| `顾@gù@H1#1` | `顾@gù@H4` | `lookback_vs_care` | 严禁将动力学回视（look back）偷换为利益相关者伦理顾念（stakeholder regard）。 |
| `顾@gù@H1#2` | `顾@gù@H1#1` | `stratum_conflation` | 跨层混用红线：顾@gù@H1#2（S3/collision_flagged）严禁混同于 顾@gù@H1#1（S1）。 |
| `顾@gù@H4` | `顾@gù@H1#1` | `stratum_conflation` | 跨层混用红线：顾@gù@H4（S3/collision_flagged）严禁混同于 顾@gù@H1#1（S1）。 |
| `验@yàn@H1` | `验@yàn@H4` | `wall1_finite_vs_universal` | 防把日常「验证通过」误作排除一切未见分支的完备保证。 |
| `齐@qí@H0` | `齐@qí@H4` | `prototype_vs_alignment` | H0 禾麦上平仅指高度均一，绝非 H4 保留差异的共镜对齐（Alignment）。 |
| `齐@qí@H1` | `齐@qí@H4` | `uniformity_vs_alignment` | H4「对齐 Alignment」是保留差异之共镜校准，绝非 H1「整齐划一」（coercive uniformity）！ |
| `齐@qí@H2` | `齐@qí@H4` | `s3_to_s1_alignment` | H2 宗法「齐家」或庄子「齐物」（S3）不可混同于现代 AI 对齐。 |
