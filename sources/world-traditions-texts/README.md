# Original-language texts quoted by row WT's tradition readings

Imported on 30 November 2026 for [row WT's study of the whole traditions](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/whole-traditions-2026-11-29/README.md). Ren approved the list on the import manifest with "Only a is enough". Tier A means public domain or an open licence. Tiers B and C are not stored:
- B: non-commercial licences;
- C: in copyright, licence unclear, or access refused.

Both are listed in the study.

Every file is bound by its SHA-256 in the [provenance](PROVENANCE.json), with:
- its source URL;
- its retrieval time;
- the works and sayings it serves;
- its licence;
- for Wikisource, the page title and revision;
- for Sefaria, the version and the licence the API reports.

The study's [`tools/verify_wt.py`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/whole-traditions-2026-11-29/tools/verify_wt.py) checks each saying's quoted text against the file it names.

The 186 files, by where they come from:
- **Greek, Latin and Pali:** PerseusDL `canonical-greekLit` and `canonical-latinLit`, OpenGreekAndLatin `First1KGreek` and `csel-dev`, the SBLGNT, papyri.info and SuttaCentral `bilara-data`, as stored on GitHub; and pages of The Latin Library.
- **Wikisource,** in Chinese, Arabic, Latin, French, Sanskrit, Russian, Persian and English, as MediaWiki API responses at a named revision. Some short titles redirect: 史記, for example, now resolves to the 點校本 pages, and one 呂氏春秋 chapter to 呂氏春秋注. A saying quoted from the earlier page is checked against the stored revision.
- **Sefaria:** chapters or books, in the Hebrew version each request returned, usually *Miqra according to the Masorah* (CC BY-SA). These include the chapters that stand in for Mechon Mamre, whose text is not openly licensed.
- **archive.org:** OCR text of public-domain printings, among them editions that stand in for possibly copyrighted modern ones: Immisch's *Politics* (1909), Roemer's *Rhetoric* (1898), Prantl's *Physics* (1879), Jones's Thucydides (1898) and Munro's Lucretius (1861).
- **Other sources:**
  - the Tanzil Uthmani Qur'an (verbatim copies only, with its notice kept);
  - the CDLI transliteration of Hammurabi's stele;
  - Project Madurai's Tirukkuṟaḷ;
  - PLOS ONE (CC BY 4.0);
  - a Perseus page of Epictetus;
  - OpenPecha's Tibetan text.

Seven PDF scans are not stored here. They are kept outside the repository, as the October archives were (`/Users/ren/Documents/theories-external/world-traditions-2026-11-30/`), and bound by SHA-256 in the provenance's `external` list. A scan cannot be checked word for word.

Two files fetched on import day were removed before landing, because they fail the criterion:
- the St Andrews Ptahhotep, whose page states no licence;
- a BaniDB response that bundles modern translations without a reuse licence.

Two Wikisource pages proved to be transclusion pages, which hold none of the text: the French *Essai sur le don* and 顧炎武's 郡縣論. They were removed too. All four are recorded under `skipped_after_download`.

The texts are pre-modern or out of copyright, except the CC BY paper and the CC0 and CC BY-SA editions, whose licences are recorded per file. None is collated with a printed edition here. Only the passages the sayings quote were read closely, and keeping whole texts or chapters does not imply reading them whole.
