#!/usr/bin/env python3
"""Add ISO 15924 `script` (and `scheme` for transliterations) to row WT's sayings, and recode
rabbinic Hebrew to hbo. Rewrites the files in place; prints what it decided and what it could not.

usage: python3 -B add_script.py [--dry]
"""
import json, sys, unicodedata, collections
from pathlib import Path

D = Path('/Users/ren/theories/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/whole-traditions-2026-11-29/sayings')
DRY = '--dry' in sys.argv

RANGES = [  # (first, last, script)
    (0x0370, 0x03FF, 'Grek'), (0x1F00, 0x1FFF, 'Grek'), (0x0400, 0x04FF, 'Cyrl'),
    (0x0590, 0x05FF, 'Hebr'), (0xFB1D, 0xFB4F, 'Hebr'), (0x0600, 0x06FF, 'Arab'), (0x0750, 0x077F, 'Arab'),
    (0xFB50, 0xFDFF, 'Arab'), (0xFE70, 0xFEFF, 'Arab'), (0x0900, 0x097F, 'Deva'), (0xA8E0, 0xA8FF, 'Deva'),
    (0x0A00, 0x0A7F, 'Guru'), (0x0A80, 0x0AFF, 'Gujr'), (0x0B80, 0x0BFF, 'Taml'), (0x0D80, 0x0DFF, 'Sinh'),
    (0x0E00, 0x0E7F, 'Thai'), (0x0F00, 0x0FFF, 'Tibt'), (0x1200, 0x139F, 'Ethi'), (0x10B00, 0x10B3F, 'Avst'),
    (0x12000, 0x1254F, 'Xsux'), (0x13000, 0x1343F, 'Egyp'), (0x3040, 0x309F, 'Hira'), (0x30A0, 0x30FF, 'Kana'),
    (0xAC00, 0xD7AF, 'Hang'), (0x1100, 0x11FF, 'Hang'), (0x4E00, 0x9FFF, 'Hani'), (0x3400, 0x4DBF, 'Hani'),
    (0x20000, 0x2A6DF, 'Hani'), (0xF900, 0xFAFF, 'Hani'),
]
def script_of(ch):
    o = ord(ch)
    for a, b, s in RANGES:
        if a <= o <= b:
            return s
    if ch.isalpha():
        name = unicodedata.name(ch, '')
        if 'LATIN' in name:
            return 'Latn'
    return None

# Characters that differ between the two Chinese standards (each pair: simplified, traditional).
PAIRS = ('则則 侯侯 迺迺 们們 为為 这這 个個 国國 说說 时時 对對 会會 学學 过過 发發 现現 经經 开開 关關 长長 门門 问問 间間 东東 车車 马馬 鸟鳥 鱼魚 龙龍 书書 乐樂 无無 与與 气氣 见見 听聽 风風 飞飛 万萬 礼禮 义義 仁仁 后後 从從 众眾 亲親 养養 爱愛 恶惡 圣聖 贤賢 战戰 胜勝 败敗 兵兵 谋謀 将將 军軍 农農 货貨 贵貴 贱賤 买買 卖賣 钱錢 财財 赋賦 税稅 实實 虚虛 应應 变變 动動 静靜 难難 杂雜 夺奪 尽盡 举舉 处處 产產 弃棄 归歸 庄莊 杨楊 墨墨 孙孫 齐齊 鲁魯 晋晉 汉漢 宋宋 刘劉 陈陳 黄黃 顾顧 观觀 览覽 论論 语語 诗詩 记記 传傳 读讀 谓謂 请請 让讓 识識 让讓 讯訊 远遠 还還 进進 运運 达達 连連 边邊 选選 疗療 药藥 医醫 脏臟 阴陰 阳陽 热熱 寒寒 气氣 脉脈 证證 虽雖 难難 两兩 灭滅 亡亡 继繼 续續 断斷 绝絕 终終 给給 结結 统統 纪紀 约約 级級 线線 练練 细細 织織 缘緣 罗羅 乡鄉 邻鄰 岁歲 历歷 厉厲 压壓 厌厭 叶葉 号號 吗嗎 听聽 园園 图圖 圆圓 场場 坏壞 块塊 坚堅 报報 处處 备備 复復 夹夾 奋奮 妇婦 宁寧 宝寶 实實 宽寬 审審 宪憲 对對 寻尋 导導 层層 岂豈 岛島 币幣 师師 帅帥 帐帳 带帶 帮幫 广廣 庆慶 庙廟 废廢 张張 弯彎 归歸 当當 录錄 彻徹 征徵 忆憶 忧憂 怀懷 态態 总總 恋戀 恳懇 惊驚 惧懼 惨慘 惯慣 戏戲 战戰 户戶 扑撲 执執 扩擴 扫掃 扬揚 护護 报報 担擔 拥擁 择擇 挂掛 挡擋 损損 换換 据據 携攜 摄攝 摆擺 敌敵 数數 斋齋 断斷 旧舊 时時 显顯 晓曉 暂暫 术術 机機 杀殺 杂雜 权權 条條 来來 杨楊 极極 构構 树樹 样樣 桥橋 检檢 楼樓 横橫 欢歡 欧歐 岁歲 毕畢 毁毀 气氣 汇匯 汤湯 沟溝 没沒 沪滬 泪淚 泽澤 洁潔 浅淺 测測 济濟 浑渾 涛濤 涨漲 渐漸 温溫 湾灣 湿濕 满滿 滤濾 灭滅 灯燈 灵靈 灾災 炉爐 点點 炼煉 烟煙 烦煩 烧燒 热熱 爷爺 牍牘 犹猶 独獨 狱獄 猎獵 献獻 环環 现現 琐瑣 电電 画畫 畅暢 疗療 疮瘡 痒癢 盐鹽 监監 盖蓋 盘盤 眯瞇 睁睜 矫矯 码碼 础礎 确確 礼禮 祸禍 离離 种種 秘祕 积積 称稱 稳穩 穷窮 窃竊 竞競 笔筆 笋筍 筑築 签簽 简簡 粮糧 纠糾 红紅 纤纖 纪紀 纯純 纲綱 纳納 纵縱 纷紛 纸紙 纹紋 纺紡 线線 练練 组組 细細 织織 终終 绍紹 经經 绑綁 绕繞 绘繪 给給 络絡 绝絕 统統 继繼 绩績 绪緒 续續 绳繩 维維 绵綿 综綜 绿綠 缓緩 编編 缘緣 缩縮 网網 罗羅 罚罰 罢罷 职職 联聯 聪聰 肃肅 肠腸 肤膚 肿腫 胁脅 胆膽 胜勝 脑腦 脚腳 脸臉 腊臘 舍捨 舰艦 艰艱 节節 芦蘆 苏蘇 苹蘋 范範 茧繭 荐薦 药藥 获獲 莹瑩 营營 萝蘿 蓝藍 虑慮 虫蟲 虽雖 蚀蝕 补補 衬襯 袜襪 装裝 规規 视視 览覽 觉覺 触觸 计計 订訂 认認 讨討 让讓 训訓 议議 讯訊 记記 讲講 许許 论論 讼訟 设設 访訪 证證 评評 识識 诉訴 词詞 译譯 试試 诗詩 诚誠 话話 诞誕 询詢 该該 详詳 语語 误誤 说說 请請 诸諸 读讀 课課 谁誰 调調 谈談 谋謀 谓謂 谢謝 谨謹 谱譜 贝貝 负負 贡貢 财財 责責 贤賢 败敗 货貨 质質 贩販 贪貪 贫貧 购購 贯貫 贱賤 贴貼 贵貴 贷貸 费費 贺賀 资資 赏賞 赐賜 赔賠 赖賴 赚賺 赛賽 赞贊 赠贈 赵趙 趋趨 跃躍 践踐 踪蹤 轨軌 轩軒 转轉 轮輪 软軟 轻輕 载載 较較 辅輔 辈輩 辉輝 输輸 辞辭 辩辯 边邊 辽遼 达達 迁遷 过過 迈邁 运運 还還 这這 进進 远遠 违違 连連 迟遲 适適 选選 逊遜 递遞 逻邏 遗遺 邓鄧 邮郵 邻鄰 郑鄭 酱醬 释釋 里裡 鉴鑒 钟鐘 钢鋼 钱錢 铁鐵 银銀 锁鎖 锐銳 错錯 锻鍛 镇鎮 长長 门門 闪閃 闭閉 问問 闯闖 闲閒 间間 闷悶 闹鬧 闻聞 阅閱 阔闊 队隊 阳陽 阴陰 阵陣 阶階 际際 陆陸 陈陳 险險 随隨 隐隱 难難 雾霧 静靜 页頁 顶頂 项項 顺順 须須 顾顧 顿頓 预預 领領 频頻 题題 颜顏 额額 风風 飞飛 饥飢 饭飯 饮飲 饰飾 饱飽 饿餓 馆館 驱驅 驳駁 驾駕 验驗 骂罵 骄驕 骑騎 骗騙 鱼魚 鲜鮮 鸟鳥 鸡雞 鸣鳴 麦麥 黄黃 齐齊 齿齒 龄齡 龙龍 龟龜')
SIMP = {p[0] for p in PAIRS.split() if len(p) == 2 and p[0] != p[1]}
TRAD = {p[1] for p in PAIRS.split() if len(p) == 2 and p[0] != p[1]}

_FILE_FORM = {}
def han_form(text, s):
    if s.get('basis') == 'stored' and s.get('path'):
        path = s['path']
        if path not in _FILE_FORM:
            raw = (Path('/Users/ren/theories') / path).read_bytes()
            for enc in ('utf-8', 'cp932', 'gb18030', 'big5'):
                try:
                    whole = raw.decode(enc); break
                except UnicodeDecodeError:
                    whole = ''
            a = sum(c in SIMP for c in whole); b = sum(c in TRAD for c in whole)
            _FILE_FORM[path] = ('Hans' if a > b else 'Hant', f'stored file has simplified {a}, traditional {b}')
        return _FILE_FORM[path]
    hint = ' '.join(str(s.get(k, '')) for k in ('url', 'edition'))
    if any(h in hint for h in ('if=gb', 'remap=gb', 'zh-hans', 'zh-cn')):
        return 'Hans', 'edition is served in simplified characters'
    n_s = sum(c in SIMP for c in text); n_t = sum(c in TRAD for c in text)
    if n_s > n_t: return 'Hans', f'simplified forms {n_s} > traditional {n_t}'
    if n_t > n_s: return 'Hant', f'traditional forms {n_t} > simplified {n_s}'
    hint = ' '.join(str(s.get(k, '')) for k in ('url', 'edition', 'path'))
    if 'zh-hans' in hint or 'zh-cn' in hint: return 'Hans', 'no distinguishing form; edition is simplified'
    return 'Hant', 'no distinguishing form; the form is the same in both standards, given as Hant'

def scheme_for(lang, text):
    lower = text
    if lang in ('san', 'pli', 'pka', 'tam', 'pan', 'guj'):
        if any(c in lower for c in 'ṁ'): return 'ISO 15919'
        if any(c in lower for c in 'āīūṛṝḷṃḥṭḍṇñṅśṣ'): return 'IAST'
        import re
        if re.search(r'[a-z][AIUMHRSNTD][a-z]', text): return 'Harvard-Kyoto'
        return 'IAST'
    if lang == 'egy': return 'Egyptological'
    if lang in ('akk', 'sux'): return 'Assyriological'
    if lang in ('bod', 'xct'): return 'Wylie'
    if lang == 'ave': return 'Avestan romanization'
    if lang == 'gez': return 'Ethiopic romanization'
    if lang in ('cmn', 'lzh'): return 'pinyin'
    if lang == 'grc': return 'Greek romanization'
    if lang in ('hbo', 'heb', 'arc', 'tmr'): return 'Hebrew romanization'
    if lang in ('arb', 'fas'): return 'Arabic romanization'
    return None

NATIVE_LATIN = {'aka', 'twi', 'lat', 'eng', 'fra', 'deu', 'spa', 'ind', 'jav', 'yor', 'nci', 'nah', 'fil', 'ono', 'ban', 'ktz', 'mri', 'haw', 'tgl', 'por', 'ita', 'nld', 'emy', 'qug', 'quz', 'iku'}

log = collections.Counter(); notes = []
for p in sorted(D.glob('*.jsonl')):
    out = []
    for line in p.read_text(encoding='utf-8').splitlines():
        if not line.strip():
            continue
        s = json.loads(line)
        if s.get('lang') == 'heb' and str(s.get('system', '')).startswith('abrahamic/rabbinic'):
            s['lang'] = 'hbo'; log['heb→hbo'] += 1
        text = unicodedata.normalize('NFC', s.get('text') or '')
        if text != (s.get('text') or ''):
            s['text'] = text; log['NFC'] += 1
        if text:
            counts = collections.Counter(x for x in (script_of(c) for c in text) if x)
            if not counts:
                notes.append(f'{s["id"]}: no letters'); continue_flag = True
            else:
                top = counts.most_common(1)[0][0]
                if top in ('Hira', 'Kana') or (s['lang'] == 'jpn' and top == 'Hani'):
                    sc = 'Jpan'
                elif top == 'Hang' or (s['lang'] in ('kor', 'okm') and top == 'Hani'):
                    sc = 'Kore'
                elif top == 'Hani' and any(k in (str(s.get('system','')) + ' ' + str(s.get('work',''))).lower() for k in ('japan', 'shinran', 'dogen', 'nishida', 'hotoku', 'sontoku', 'baigan', 'engishiki', 'jodo')):
                    sc = 'Jpan'
                elif top == 'Hani' and any(k in (str(s.get('system','')) + ' ' + str(s.get('work',''))).lower() for k in ('korea', 'wonhyo', 'jinul', 'chinul', 'donghak', 'choe', 'toegye', 'yulgok', 'son byeong')):
                    sc = 'Kore'
                elif top == 'Hani':
                    sc, why = han_form(text, s)
                    log[f'Han→{sc}'] += 1
                else:
                    sc = top
                s['script'] = sc; log[f'script {sc}'] += 1
                if sc == 'Latn' and s['lang'] not in NATIVE_LATIN:
                    sch = scheme_for(s['lang'], text)
                    if sch:
                        s['scheme'] = sch; log[f'scheme {sch}'] += 1
                    else:
                        notes.append(f'{s["id"]}: Latin text in {s["lang"]}, no scheme assigned')
                if len(counts) > 1:
                    minor = [k for k, v in counts.items() if k != top and v > 2]
                    if minor: notes.append(f'{s["id"]}: mixed scripts {dict(counts)}; given {sc}')
        out.append(json.dumps(s, ensure_ascii=False))
    if not DRY:
        p.write_text('\n'.join(out) + '\n', encoding='utf-8')
for k, v in sorted(log.items()): print(f'{v:5d}  {k}')
print(f'{len(notes)} notes')
for n in notes[:40]: print('  ', n)
