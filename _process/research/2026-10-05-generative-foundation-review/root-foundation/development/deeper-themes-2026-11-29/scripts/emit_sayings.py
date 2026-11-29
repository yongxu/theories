"""Emit row DT's sayings, links and terms (row WS format) into DT's study folder.

Stored sayings are read verbatim from their files by substring and hashed; nothing is retyped.
Sayings that came from row WT's reports carry no text (WT paraphrased; the original is owed).
Usage: python3 -I emit_sayings.py /Users/ren/theories
"""
import hashlib, json, sys, unicodedata
from pathlib import Path

root = Path(sys.argv[1])
out = root / "_process/research/2026-10-05-generative-foundation-review/root-foundation/development/deeper-themes-2026-11-29"
WT = "tmp/whole-traditions-2026-11-29/reads/"
READ_BY = "Claude (row DT), 29 Nov 2026"

def stored(path, start, end):
    p = root / "sources" / path
    raw = p.read_bytes()
    text = raw.decode("utf-8")
    i = text.index(start)
    j = text.index(end, i) + len(end)
    line = text[:i].count("\n") + 1
    return {"text": unicodedata.normalize("NFC", text[i:j]),
            "basis": "stored",
            "source": {"path": "sources/" + path, "sha256": hashlib.sha256(raw).hexdigest(), "line": line}}

S = []   # sayings
def say(id_, lang, script, system, work, locator, period, body, derives=None, renderings=None, note=None):
    d = {"id": id_, "lang": lang, "script": script, "system": system, "work": work,
         "locator": locator, "period": period}
    d.update(body)
    d["renderings"] = renderings or []
    d["derives_from"] = derives or []
    if note: d["note"] = note
    S.append(d)

CC = "chinese-classical-texts/atlas-v9.1/evidence/texts/"
CT = "civilization-thought-v1.0/evidence/"

say("s-chinese-mengzi-4a17-quan", "lzh", "Hans", "chinese/confucian/mencian", "《孟子·离娄上》", "4A17", "c. 300 BCE",
    stored(CC + "R02.txt", "曰：“嫂溺不援", "权也。”"),
    renderings=[{"lang": "eng", "text": "Not to rescue a drowning sister-in-law is to be a wolf. That men and women do not touch hands in giving and receiving is the rite; to pull a drowning sister-in-law out by the hand is weighing (quan).", "translator": "Claude (row DT), working rendering", "source": "this file"}])
say("s-chinese-mengzi-7a26-zhizhong-wuquan", "lzh", "Hans", "chinese/confucian/mencian", "《孟子·尽心上》", "7A26", "c. 300 BCE",
    stored(CC + "R02.txt", "子莫‘执中’", "举一而废百也。"),
    renderings=[{"lang": "eng", "text": "Zimo holds the middle, and holding the middle is nearer. But holding the middle without weighing is like holding to one point. What is hateful in holding to one point is that it robs the Way: it lifts up one and discards a hundred.", "translator": "Claude (row DT), working rendering", "source": "this file"}])
say("s-chinese-zhongyong-shizhong", "lzh", "Hant", "chinese/confucian/zhongyong", "《中庸》", "第二章", "c. 3rd c. BCE",
    stored(CT + "additions/ru1/RU1-S-ZY.txt", "君子中庸，小人反中庸", "小人而無忌憚也。"),
    renderings=[{"lang": "eng", "text": "The noble person keeps the mean; the petty person goes against it. The noble person's mean is being timely in the mean; the petty person's is having no restraint.", "translator": "Claude (row DT), working rendering", "source": "this file"}])
say("s-chinese-zhuangzi-fangsheng-fangsi", "lzh", "Hans", "chinese/daoist/zhuangzi", "《庄子·齐物论》", "彼是方生之说", "c. 4th–3rd c. BCE",
    stored(CC + "DS05.txt", "彼是，方生之说也", "方不可方可。"),
    renderings=[{"lang": "eng", "text": "'That' and 'this' are the saying of arising together. Even so: just as arising, just as dying; just as dying, just as arising; just as allowable, just as not; just as not, just as allowable.", "translator": "Claude (row DT), working rendering", "source": "this file"}],
    note="Said of 彼 and 是 (that and this, two standpoints) arising together; reading it of birth and death is a later reading.")
say("s-chinese-laozi-48-weidao-risun", "lzh", "Hans", "chinese/daoist/laozi", "《老子》", "四十八章", "c. 4th c. BCE",
    stored(CT + "texts/YD-LAO-BASE.txt", "为学日益，为道日损", "无为而无不为。"),
    renderings=[{"lang": "eng", "text": "In learning, one adds daily; in the Way, one subtracts daily. Subtract and subtract again, until there is no forcing; with no forcing, nothing is left undone.", "translator": "Claude (row DT), working rendering", "source": "this file"}])
say("s-chinese-wangbi-laozi-48", "lzh", "Hans", "chinese/daoist/xuanxue/wang-bi", "王弼《老子注》", "四十八章注", "3rd c. CE",
    stored(CT + "texts/DS01.txt", "务欲进其所能", "务欲反虚无也。"),
    derives=[{"saying": "s-chinese-laozi-48-weidao-risun", "kind": "commentary"}],
    note="The span holds the base line 为道日损 between Wang Bi's two notes.")
say("s-chinese-xici-shengsheng", "lzh", "Hans", "chinese/yijing/yizhuan", "《易传·系辞上》", "第五章", "c. 3rd–2nd c. BCE",
    stored(CT + "texts/DS02.txt", "富有之谓大业", "生生之谓易"),
    renderings=[{"lang": "eng", "text": "Rich possession is called the great work; daily renewal is called the full virtue; generating and generating again is called change.", "translator": "Claude (row DT), working rendering", "source": "this file"}])
say("s-chinese-zhuxi-benyi-shengsheng", "lzh", "Hant", "chinese/neo-confucian/zhu-xi", "朱熹《周易本义》卷七", "系辞上 生生之谓易注", "12th c. CE",
    stored(CT + "texts/YD-ZX7.txt", "生生之謂易〈", "皆然也〉"),
    derives=[{"saying": "s-chinese-xici-shengsheng", "kind": "commentary"}],
    renderings=[{"lang": "eng", "text": "Yin generates yang and yang generates yin; their change has no end. Pattern and text are both so.", "translator": "Claude (row DT), working rendering", "source": "this file"}])

# Sayings from row WT's reports: WT read the originals online and paraphrased; the verbatim text is owed.
WTS = [
 ("s-indian-gita-2-47", "san", "Deva", "indian/bhagavad-gita", "Bhagavad Gītā", "2.47; 2.54–72", "ending", "indian.md", "section H, 'DT · Acting without attachment and steady wisdom'"),
 ("s-indian-samkhya-karika-62-68", "san", "Deva", "indian/samkhya", "Sāṃkhyakārikā", "62, 68", "ending", "indian.md", "section H, 'DT · Ending and release'"),
 ("s-indian-yoga-sutra-4-34", "san", "Deva", "indian/yoga", "Yoga Sūtra", "4.34", "ending", "indian.md", "section H, 'DT · Ending and release'"),
 ("s-indian-jain-tattvartha-10-2-5", "san", "Deva", "indian/jain", "Tattvārthasūtra", "10.2–5", "ending", "indian.md", "section H, 'DT · Ending and release'"),
 ("s-tamil-kural-635", "tam", "Taml", "tamil/tirukkural", "Tirukkuṟaḷ", "635", "practical", "indian.md", "section H, 'DT · Practical judgment'"),
 ("s-indian-carvaka-sarvadarsana-1", "san", "Deva", "indian/carvaka", "Mādhava, Sarvadarśanasaṃgraha", "ch. I", "flourishing", "indian.md", "section H, 'DT · Flourishing'"),
 ("s-buddhist-sn-22-59", "pli", "Latn", "buddhist/pali-nikaya", "Saṃyutta Nikāya", "SN 22.59 §§6–11", "ending", "buddhist.md", "section H, 'DT, impermanence and release'"),
 ("s-buddhist-sa-293", "lzh", "Hant", "buddhist/agama", "《雜阿含經》", "293", "ending", "buddhist.md", "section H, 'DT, impermanence and release'"),
 ("s-buddhist-sn-12-23", "pli", "Latn", "buddhist/pali-nikaya", "Saṃyutta Nikāya", "SN 12.23 §§2–4", "flourishing", "buddhist.md", "section H, 'DT, flourishing'"),
 ("s-buddhist-mn-61", "pli", "Latn", "buddhist/pali-nikaya", "Majjhima Nikāya", "MN 61 §§8–11", "practical", "buddhist.md", "section H, 'DT, practical discernment'"),
 ("s-greek-aristotle-ne-6-7-8", "grc", "Grek", "greek/peripatetic", "Aristotle, Nicomachean Ethics", "VI.7–8, 1141b–1142a", "practical", "greek-roman.md", "section H, 'DT · Practical wisdom'"),
 ("s-greek-aristotle-ne-1-7", "grc", "Grek", "greek/peripatetic", "Aristotle, Nicomachean Ethics", "I.7, 1098a", "flourishing", "greek-roman.md", "section H, 'DT · Flourishing'"),
 ("s-greek-epictetus-handbook-5", "grc", "Grek", "greek/stoic", "Epictetus, Handbook", "5", "ending", "greek-roman.md", "section H, 'DT · Ending'"),
 ("s-greek-epicurus-menoeceus-124-127", "grc", "Grek", "greek/epicurean", "Epicurus, Letter to Menoeceus", "124–127", "ending", "greek-roman.md", "section H, 'DT · Ending'"),
 ("s-roman-lucretius-3-972-977", "lat", "Latn", "roman/epicurean", "Lucretius, De rerum natura", "III.972–977", "ending", "greek-roman.md", "section H, 'DT · Ending'"),
 ("s-abrahamic-qohelet-3-19-20", "hbo", "Hebr", "abrahamic/hebrew-bible/wisdom", "Qohelet (Ecclesiastes)", "3:19–20", "ending", "abrahamic.md", "section H, 'DT · ending'"),
 ("s-abrahamic-qohelet-3-12-13", "hbo", "Hebr", "abrahamic/hebrew-bible/wisdom", "Qohelet (Ecclesiastes)", "3:12–13", "flourishing", "abrahamic.md", "section H, 'DT · flourishing'"),
 ("s-abrahamic-proverbs-1-7", "hbo", "Hebr", "abrahamic/hebrew-bible/wisdom", "Proverbs", "1:7", "practical", "abrahamic.md", "section H, 'DT · practical wisdom'"),
 ("s-islamic-ghazali-deliverance", "arb", "Arab", "islamic/sufi/al-ghazali", "al-Ghazālī, al-Munqidh min al-ḍalāl", "Field tr. 1909, p. 42", "practical", "abrahamic.md", "section H, 'DT · practical wisdom'"),
 ("s-chinese-zihuazi-guisheng", "lzh", "Hant", "chinese/zajia/lushi-chunqiu", "《吕氏春秋·贵生》 (子华子)", "贵生", "ending", "chinese-beyond.md", "section H, 'DT, ending and flourishing'"),
 ("s-chinese-shijing-mugua", "lzh", "Hant", "chinese/shijing", "《诗经·卫风·木瓜》", "木瓜", "flourishing", "chinese-beyond.md", "section H, 'DT, ending and flourishing'"),
 ("s-chinese-lushi-chunqiu-chajin", "lzh", "Hant", "chinese/zajia/lushi-chunqiu", "《吕氏春秋·察今》", "察今", "practical", "chinese-beyond.md", "section H, 'DT, practical wisdom'"),
 ("s-african-mbiti-living-dead", "eng", "Latn", "african/religion-and-philosophy/mbiti", "John S. Mbiti, African Religions and Philosophy", "ch. 3(f), Anchor ed., pp. 31–33", "ending", "indigenous-african.md", "section H, 'DT, ending'"),
 ("s-indigenous-kichwa-sumak-kawsay", "spa", "Latn", "indigenous/andean/kichwa", "Luis Macas", "2010, p. 14", "flourishing", "indigenous-african.md", "section H, 'DT, flourishing'"),
 ("s-indigenous-sarayaku-kawsak-sacha", "spa", "Latn", "indigenous/amazonian/kichwa-sarayaku", "Sarayaku, Kawsak Sacha", "foreword", "flourishing", "indigenous-african.md", "section H, 'DT, flourishing'"),
 ("s-indigenous-anishinaabe-mino-bimaadiziwin", "eng", "Latn", "indigenous/anishinaabe", "GLIFWC, Anishinaabe Inakonigewin (Law)", "training slides part 1", "flourishing", "indigenous-african.md", "section H, 'DT, flourishing'"),
 ("s-african-yoruba-ifa-verse-choice", "eng", "Latn", "african/yoruba/ifa", "Kọ́lá Abímbọ́lá", "§3", "practical", "indigenous-african.md", "section H, 'DT, practical wisdom'"),
 ("s-pacific-navigation-swell", "eng", "Latn", "pacific/wayfinding", "Thompson", "as cited by WT", "practical", "indigenous-african.md", "section H, 'DT, practical wisdom'"),
 ("s-greek-hippocratic-pilot", "grc", "Grek", "greek/hippocratic", "Ancient Medicine (Adams tr.)", "§9", "practical", "medicine.md", "section H, 'DT, practical discernment'"),
 ("s-tibetan-medicine-root-tantra-6", "bod", "Tibt", "tibetan/medicine/rgyud-bzhi", "rGyud bzhi, Root Tantra", "ch. 6", "flourishing", "medicine.md", "section H, 'DT, flourishing'"),
 ("s-nahua-florentine-codex-tlamatini", "nci", "Latn", "mesoamerican/nahua", "Florentine Codex", "Book X, fol. 19v", "practical", "unopened.md", "section H, 'DT, practical wisdom'"),
 ("s-malay-ilmu-padi", "ind", "Latn", "austronesian/malay-indonesian/proverb", "Kamus Bahasa Indonesia–Bakumpai II", "p. 141, runduk", "practical", "unopened.md", "section H, 'DT, practical wisdom'"),
 ("s-mesopotamian-gilgamesh-sb-11", "akk", "Xsux", "mesopotamian/babylonian", "Epic of Gilgamesh, Standard Babylonian", "XI 305–309, 322–328", "ending", "unopened.md", "section H, 'DT, ending and what makes a life worth living'"),
 ("s-mesopotamian-gilgamesh-huwawa-a", "sux", "Xsux", "mesopotamian/sumerian", "Gilgamesh and Huwawa A", "4–7", "ending", "unopened.md", "section H, 'DT, ending and what makes a life worth living'"),
]
THEME_PAGE = {"ending": "dt-ending-and-letting-go", "flourishing": "dt-flourishing-beyond-continuing", "practical": "dt-practical-wisdom"}
# Row WT's own sayings for the same writings (development/whole-traditions-2026-11-29/sayings/): link to them, do not repeat them.
WT_IDS = {
 "s-indian-gita-2-47": ["s-indian-gita-fruit", "s-indian-gita-steady"],
 "s-indian-samkhya-karika-62-68": ["s-indian-sk-nature-released", "s-indian-sk-isolation"],
 "s-indian-yoga-sutra-4-34": ["s-indian-ys-release"],
 "s-tamil-kural-635": ["s-indian-kural-counsel"],
 "s-indian-carvaka-sarvadarsana-1": ["s-indian-madhava-enjoyment"],
 "s-buddhist-sn-22-59": ["s-buddhist-appropriating-the-aggregates", "s-buddhist-disenchantment-and-release"],
 "s-buddhist-sa-293": ["s-buddhist-end-of-succession"],
 "s-buddhist-sn-12-23": ["s-buddhist-gladness-to-concentration"],
 "s-buddhist-mn-61": ["s-buddhist-examining-action"],
 "s-greek-aristotle-ne-6-7-8": ["s-greek-aristotle-particulars"],
 "s-greek-aristotle-ne-1-7": ["s-greek-aristotle-function", "s-greek-aristotle-self-sufficient-life"],
 "s-greek-epictetus-handbook-5": ["s-greek-epictetus-death-judgment"],
 "s-greek-epicurus-menoeceus-124-127": ["s-greek-epicurus-death-sensation"],
 "s-roman-lucretius-3-972-977": ["s-roman-lucretius-prenatal-mirror"],
 "s-abrahamic-qohelet-3-19-20": ["s-abrahamic-eccl-mortality"],
 "s-abrahamic-qohelet-3-12-13": ["s-abrahamic-eccl-enjoyment"],
 "s-abrahamic-proverbs-1-7": ["s-abrahamic-prov-reverence"],
 "s-islamic-ghazali-deliverance": ["s-abrahamic-ghazali-renunciation"],
 "s-chinese-zihuazi-guisheng": ["s-chinese-lushi-zihuazi-ranks", "s-chinese-lushi-forced-life"],
 "s-chinese-shijing-mugua": ["s-chinese-shijing-mugua-lasting-affection"],
 "s-chinese-lushi-chunqiu-chajin": ["s-chinese-lushi-laws-and-time", "s-chinese-lushi-changed-ford"],
 "s-african-mbiti-living-dead": ["s-african-mbiti-living-dead"],
 "s-indigenous-kichwa-sumak-kawsay": ["s-indigenous-macas-sumak-kawsay"],
 "s-indigenous-sarayaku-kawsak-sacha": ["s-indigenous-sarayaku-living-forest"],
 "s-indigenous-anishinaabe-mino-bimaadiziwin": ["s-indigenous-anishinaabe-living-well"],
 "s-african-yoruba-ifa-verse-choice": ["s-african-abimbola-ifa-counsel"],
 "s-pacific-navigation-swell": ["s-indigenous-thompson-swell"],
 "s-greek-hippocratic-pilot": ["s-greek-ancient-medicine-pilot-in-a-storm"],
 "s-tibetan-medicine-root-tantra-6": ["s-tibetan-four-tantras-flowers-and-fruits"],
 "s-nahua-florentine-codex-tlamatini": ["s-mesoamerican-florentine-good-tlamatini"],
 "s-malay-ilmu-padi": ["s-southeast-asian-rice-head-bows"],
 "s-mesopotamian-gilgamesh-sb-11": ["s-near-eastern-gilgamesh-lost-plant", "s-near-eastern-gilgamesh-wall-of-uruk"],
 "s-mesopotamian-gilgamesh-huwawa-a": ["s-near-eastern-gilgamesh-huwawa-name"],
}
for (id_, lang, script, system, work, loc, theme, rep, sec) in WTS:
    if id_ in WT_IDS: continue
    say(id_, lang, script, system, work, loc, "", {"text": "", "basis": "cited", "owed": "verbatim original from the edition row WT read"},
        derives=[{"work": WT + rep + ", " + sec, "kind": "quotation"}])

L = []   # links
def link(s, w, rel, note, part=""):
    L.append({"saying": s, "wisdom": w, "relation": rel, "part": part, "note": note, "read_by": READ_BY, "checked": False})

link("s-chinese-mengzi-4a17-quan", "dt-practical-wisdom", "agreement", "The rule 男女授受不亲 acts through one reading (man or woman); the purpose it serves varies within that reading's class where a life is at stake, so no rule through that reading serves it (GuardHorizon.uniform_policy_iff_fiber_feasible); 权 is acting on a finer reading.", "经与权")
link("s-chinese-mengzi-7a26-zhizhong-wuquan", "dt-practical-wisdom", "scope", "Mencius speaks of a fixed middle among positions (Yang, Mo); the law TimedReadingFit.initial_reading_margin_iff is of a fixed act against courses in time: it keeps a margin forever on every course moving at most d per step only when d = 0. The law is one reading of 执中无权, not its whole.", "执中无权")
link("s-chinese-zhongyong-shizhong", "dt-practical-wisdom", "scope", "时中 read as acting on the present reading: a reading l steps late needs margin d·l, exactly (TimedReadingFit.late_reading_margin_iff).", "时中")
link("s-chinese-zhuangzi-fangsheng-fangsi", "whole-persists-through-generation", "scope", "The line is said of standpoints arising together (彼是方生); read of formations, a whole of ending parts persists only through ever new parts.", "方生方死")
link("s-chinese-zhuangzi-fangsheng-fangsi", "bounded-census-keeps-pace", "scope", "Under a bounded census arising recurs exactly when ceasing recurs: arising and ceasing go together, read of formations, not of standpoints.", "方生方死")
link("s-chinese-laozi-48-weidao-risun", "dt-ending-and-letting-go", "scope", "Laozi's 损 is subtraction toward 无为; the laws read one case of it: on noiseless courses moving at most d per step, every rule acting on readings whose newest is a steps old errs by at least d·a (ReadingAge.newest_and_weighted_margins), and a weighted average's worst lag is d times its weighted mean age (ReadingWeight.tracks_all_courses_iff).", "为道日损")
link("s-chinese-xici-shengsheng", "dt-flourishing-beyond-continuing", "agreement", "生生 and 日新: a course keeps widening exactly with retention and arisings outside every finite list (Reaching.keepsWidening_iff_kindsAriseOutside), and makes every carrier of the possible take ever more distinct values (distinct_carrier_values_of_opening).", "生生之谓易")
link("s-chinese-zhuxi-benyi-shengsheng", "dt-flourishing-beyond-continuing", "scope", "Zhu Xi reads 生生 as yin and yang generating each other without end; the laws state opening without end, not alternation: alternation alone can return (the relay in what-keeping-widening-needs).", "其变无穷")
for (id_, lang, script, system, work, loc, theme, rep, sec) in WTS:
    rel = "scope"
    note = "Placed by row WT under this theme; the relation is to be read from the original."
    if id_ in ("s-indian-samkhya-karika-62-68",):
        rel, note = "contrary-reading", "Sāṃkhya's witness that never acts: release as the ceasing of activity, against an account rooted in continuation (WT reads/indian.md section F)."
    if id_ in ("s-buddhist-sa-293", "s-buddhist-sn-22-59"):
        rel, note = "contrary-reading", "Ending a continuation (相续灭) as the good sought, against an account rooted in continuation (WT reads/buddhist.md section F; the account's registered contrary at review/BUDDHIST-THOUGHT.md#b-06)."
    if id_ == "s-indian-carvaka-sarvadarsana-1":
        rel, note = "divergence", "An internal opponent to release as the highest end: embodied enjoyment defended though mixed with pain."
    for target in WT_IDS.get(id_, [id_]):
        link(target, THEME_PAGE[theme], rel, note)

T = [
 {"id": "t-lzh-chinese-confucian-mencian-quan", "word": "权", "lang": "lzh", "system": "chinese/confucian/mencian", "sense": {"en": "weighing: acting on what the case is, where the standing rule (经, 礼) reads it too coarsely", "zh": "权衡：于常规（经、礼）所读过粗之处，依其实而行"}},
 {"id": "t-lzh-chinese-confucian-mencian-jing", "word": "经", "lang": "lzh", "system": "chinese/confucian/mencian", "sense": {"en": "the standing rule, acted through a fixed reading", "zh": "常规，依一定之读而行"}},
 {"id": "t-lzh-chinese-confucian-zhongyong-shizhong", "word": "时中", "lang": "lzh", "system": "chinese/confucian/zhongyong", "sense": {"en": "being in the mean at the time: the mean of the present case, not a point fixed once", "zh": "随时而中：中于当下之实，非一定之点"}},
 {"id": "t-lzh-chinese-confucian-mencian-zhiyi", "word": "执一", "lang": "lzh", "system": "chinese/confucian/mencian", "sense": {"en": "holding to one point: a middle fixed once and not weighed again", "zh": "执守一点：中一定而不复权"}},
 {"id": "t-lzh-chinese-daoist-laozi-sun", "word": "损", "lang": "lzh", "system": "chinese/daoist/laozi", "sense": {"en": "subtracting, letting go of what is added, toward no forcing (无为)", "zh": "减去所益，以至于无为"}},
 {"id": "t-lzh-chinese-yijing-yizhuan-shengsheng", "word": "生生", "lang": "lzh", "system": "chinese/yijing/yizhuan", "sense": {"en": "generating and generating again: change that opens without end", "zh": "生而又生：变而无穷"}},
 {"id": "t-lzh-chinese-daoist-zhuangzi-fangsheng", "word": "方生", "lang": "lzh", "system": "chinese/daoist/zhuangzi", "sense": {"en": "arising together: this and that come to be at once, each through the other", "zh": "并生：彼与是同时而起，相因而成"}},
]

out.mkdir(parents=True, exist_ok=True)
for name, rows in (("sayings.jsonl", S), ("links.jsonl", L), ("terms.jsonl", T)):
    with open(out / name, "w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
print(len(S), "sayings;", len(L), "links;", len(T), "terms ->", out)
