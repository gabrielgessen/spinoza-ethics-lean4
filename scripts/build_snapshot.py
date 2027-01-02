"""Build frozen manifest and verbatim-anchored Part I snapshot for Spinoza's Ethics."""
from __future__ import annotations

import datetime
import hashlib
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPUS_PATH = ROOT / "corpus" / "ethics_elwes_pg3800.txt"
MANIFEST_PATH = ROOT / "corpus" / "manifest.json"
SNAPSHOT_PATH = ROOT / "data" / "snapshot.json"

SOURCE_URL = "https://www.gutenberg.org/cache/epub/3800/pg3800.txt"
SOURCE_ID = "ethics_elwes_pg3800"


def normalize_ws(s: str) -> str:
    return " ".join(s.split())


def norm_span_to_raw_span(raw_slice: str, norm_start: int, norm_end: int) -> tuple[int, int]:
    """Map a [norm_start, norm_end) character span in normalize_ws(raw_slice)
    back to the exact [raw_start, raw_end) 0-based character span in raw_slice."""
    norm_chars: list[str] = []
    # For each char in norm_chars, record (raw_char_start, raw_char_end)
    char_spans: list[tuple[int, int]] = []
    i = 0
    n = len(raw_slice)
    # Skip leading whitespace
    while i < n and raw_slice[i].isspace():
        i += 1
    while i < n:
        if raw_slice[i].isspace():
            ws_start = i
            while i < n and raw_slice[i].isspace():
                i += 1
            if i < n:  # only emit space if not trailing
                norm_chars.append(" ")
                char_spans.append((ws_start, i))
        else:
            norm_chars.append(raw_slice[i])
            char_spans.append((i, i + 1))
            i += 1
    norm_str = "".join(norm_chars)
    if norm_start < 0 or norm_end <= norm_start or norm_end > len(norm_str):
        raise ValueError(f"Invalid normalized span [{norm_start}, {norm_end}) for len={len(norm_str)}")
    raw_start = char_spans[norm_start][0]
    raw_end = char_spans[norm_end - 1][1]
    return raw_start, raw_end


def extract_between_with_span(
    text: str, start_marker: str, end_marker: str, base_offset: int, search_from: int = 0
) -> tuple[str, int, int]:
    s = text.find(start_marker, search_from)
    if s == -1:
        raise ValueError(f"Start marker not found: {start_marker!r}")
    e = text.find(end_marker, s + len(start_marker))
    if e == -1:
        raise ValueError(f"End marker not found: {end_marker!r}")
    raw_chunk = text[s:e]
    # Trim leading/trailing whitespace while keeping exact raw offsets
    ltrim = 0
    while ltrim < len(raw_chunk) and raw_chunk[ltrim].isspace():
        ltrim += 1
    rtrim = len(raw_chunk)
    while rtrim > ltrim and raw_chunk[rtrim - 1].isspace():
        rtrim -= 1
    return raw_chunk[ltrim:rtrim], base_offset + s + ltrim, base_offset + s + rtrim


def main() -> None:
    raw_bytes = CORPUS_PATH.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    raw_corpus = raw_bytes.decode("utf-8-sig")

    frozen_at = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    # Isolate Part I (up to PROP. XVI.), Part III, and Part IV inside raw_corpus
    p1_start = raw_corpus.find("PART I. CONCERNING GOD.")
    p1_end = raw_corpus.find("PROP. XVI.", p1_start)
    p3_start = raw_corpus.find("PART III.")
    p4_start = raw_corpus.find("PART IV:")
    p5_start = raw_corpus.find("PART V:")
    if -1 in (p1_start, p1_end, p3_start, p4_start, p5_start):
        raise RuntimeError("Could not locate Part I / III / IV / V spans.")
    part1 = raw_corpus[p1_start:p1_end]
    part3 = raw_corpus[p3_start:p4_start]
    part4 = raw_corpus[p4_start:p5_start]

    # Define ordered section anchors inside Part I (exact text in PG #3800)
    # Each tuple: (id, ref, kind, start_marker, end_marker, quote_to_verify, summary)
    specs = [
        # Definitions I-VIII
        ("e1d1", "E1D1", "definition", "I.  By that which is self--caused", "II.  A thing is called finite",
         "By that which is self--caused, I mean that of which the essence involves existence",
         "Definition I: Self-caused means essence involves existence / only conceivable as existent."),
        ("e1d2", "E1D2", "definition", "II.  A thing is called finite", "III.  By substance",
         "A thing is called finite after its kind, when it can be limited by another thing of the same nature",
         "Definition II: Finite after its kind means limitable by another thing of the same nature."),
        ("e1d3", "E1D3", "definition", "III.  By substance", "IV.  By attribute",
         "By substance, I mean that which is in itself, and is conceived through itself",
         "Definition III: Substance is in itself and conceived through itself, independently of any other conception."),
        ("e1d4", "E1D4", "definition", "IV.  By attribute", "V.  By mode",
         "By attribute, I mean that which the intellect perceives as constituting the essence of substance.",
         "Definition IV: Attribute is perceived by intellect as constituting the essence of substance."),
        ("e1d5", "E1D5", "definition", "V.  By mode", "VI.  By God",
         "that which exists in, and is conceived through, something other than itself.",
         "Definition V: Mode exists in and is conceived through something other than itself."),
        ("e1d6", "E1D6", "definition", "VI.  By God", "VII.  That thing is called free",
         "By God, I mean a being absolutely infinite--that is, a substance consisting in infinite attributes",
         "Definition VI: God is an absolutely infinite substance consisting of all/infinite attributes."),
        ("e1d7", "E1D7", "definition", "VII.  That thing is called free", "VIII.  By eternity",
         "That thing is called free, which exists solely by the necessity of its own nature",
         "Definition VII: Free exists solely by necessity of its own nature and acts from itself alone."),
        ("e1d8", "E1D8", "definition", "VIII.  By eternity", "AXIOMS.",
         "By eternity, I mean existence itself, in so far as it is conceived necessarily to follow solely from the definition",
         "Definition VIII: Eternity is existence following necessarily from definition alone."),

        # Axioms I-VII
        ("e1a1", "E1A1", "axiom", "I.  Everything which exists", "II.  That which cannot be conceived",
         "Everything which exists, exists either in itself or in something else.",
         "Axiom I: Every existing thing is either in itself or in something else."),
        ("e1a2", "E1A2", "axiom", "II.  That which cannot be conceived", "III.  From a given definite cause",
         "That which cannot be conceived through anything else must be conceived through itself.",
         "Axiom II: What cannot be conceived through another must be conceived through itself."),
        ("e1a3", "E1A3", "axiom", "III.  From a given definite cause", "IV.  The knowledge of an effect",
         "From a given definite cause an effect necessarily follows",
         "Axiom III: Definite cause implies effect necessarily follows; no cause implies no effect."),
        ("e1a4", "E1A4", "axiom", "IV.  The knowledge of an effect", "V.  Things which have nothing in common",
         "The knowledge of an effect depends on and involves the knowledge of a cause.",
         "Axiom IV: Knowledge of an effect depends on and involves knowledge of its cause."),
        ("e1a5", "E1A5", "axiom", "V.  Things which have nothing in common", "VI.  A true idea",
         "Things which have nothing in common cannot be understood, the one by means of the other",
         "Axiom V: Things with nothing in common cannot be conceived through each other."),
        ("e1a6", "E1A6", "axiom", "VI.  A true idea", "VII.  If a thing can be conceived",
         "A true idea must correspond with its ideate or object.",
         "Axiom VI: A true idea must agree with its object."),
        ("e1a7", "E1A7", "axiom", "VII.  If a thing can be conceived", "PROPOSITIONS.",
         "If a thing can be conceived as non--existing, its essence does not involve existence.",
         "Axiom VII: Conceivable as non-existing implies essence does not involve existence."),

        # Propositions I-XV + key Corollaries
        ("e1p1", "E1P1", "proposition", "PROP. I.", "PROP. II.",
         "Substance is by nature prior to its modifications.",
         "Proposition I: Substance is by nature prior to its modes (from Defs III & V)."),
        ("e1p2", "E1P2", "proposition", "PROP. II.", "PROP. III.",
         "Two substances, whose attributes are different, have nothing in common.",
         "Proposition II: Two substances with different attributes have nothing in common."),
        ("e1p3", "E1P3", "proposition", "PROP. III.", "PROP. IV.",
         "Things which have nothing in common cannot be one the cause of the other.",
         "Proposition III: Things with nothing in common cannot cause one another (from Axs IV & V)."),
        ("e1p4", "E1P4", "proposition", "PROP. IV.", "PROP. V.",
         "Two or more distinct things are distinguished one from the other, either by the difference of the attributes of the substances, or by the difference of their modifications.",
         "Proposition IV: Distinct things are distinguished only by attributes or modifications."),
        ("e1p5", "E1P5", "proposition", "PROP. V.", "PROP. VI.",
         "There cannot exist in the universe two or more substances having the same nature or attribute.",
         "Proposition V: No two distinct substances can share an attribute (target of Leibniz's 1678 objection)."),
        ("e1p6", "E1P6", "proposition", "PROP. VI.", "Corollary.--Hence it follows",
         "One substance cannot be produced by another substance.",
         "Proposition VI: One substance cannot be produced by another substance."),
        ("e1p6_cor", "E1P6 Cor.", "corollary", "Corollary.--Hence it follows", "PROP. VII.",
         "if substance be produced by an external cause, the knowledge of it would depend on the knowledge of its cause (Ax. iv.), and (by Def. iii.) it would itself not be substance.",
         "Proposition VI Corollary: Direct proof from Def III + Ax IV bypassing E1P5 completely!"),
        ("e1p7", "E1P7", "proposition", "PROP. VII.", "PROP. VIII.",
         "Existence belongs to the nature of substances.",
         "Proposition VII: Existence belongs to the nature of substance (requires PSR hidden premise)."),
        ("e1p8", "E1P8", "proposition", "PROP. VIII.", "Note I.--As finite existence",
         "Every substance is necessarily infinite.",
         "Proposition VIII: Every substance is necessarily infinite (from Def II, E1P5, E1P7)."),
        ("e1p9", "E1P9", "proposition", "PROP. IX.", "PROP. X.",
         "The more reality or being a thing has, the greater the number of its attributes (Def. iv.).",
         "Proposition IX: Greater reality implies greater number of attributes."),
        ("e1p10", "E1P10", "proposition", "PROP. X.", "Note--It is thus evident",
         "Each particular attribute of the one substance must be conceived through itself.",
         "Proposition X: Each attribute of substance must be conceived through itself."),
        ("e1p11", "E1P11", "proposition", "PROP. XI.", "Another proof.--Of everything whatsoever",
         "God, or substance, consisting of infinite attributes, of which each expresses eternal and infinite essentiality, necessarily exists.",
         "Proposition XI (First Proof): Ontological argument for God's necessary existence."),
        ("e1p11_p2", "E1P11 Proof 2", "proposition", "Another proof.--Of everything whatsoever", "Another proof.--The potentiality",
         "Of everything whatsoever a cause or reason must be assigned, either for its existence, or for its non--existence",
         "Proposition XI (Second Proof): Explicit Principle of Sufficient Reason for existence and non-existence."),
        ("e1p12", "E1P12", "proposition", "PROP. XII.", "PROP. XIII.",
         "No attribute of substance can be conceived from which it would follow that substance can be divided.",
         "Proposition XII: No attribute allows substance to be divided."),
        ("e1p13", "E1P13", "proposition", "PROP. XIII.", "PROP. XIV.",
         "Substance absolutely infinite is indivisible.",
         "Proposition XIII: Substance absolutely infinite is indivisible."),
        ("e1p14", "E1P14", "proposition", "PROP. XIV.", "Corollary I.--Clearly, therefore",
         "Besides God no substance can be granted or conceived.",
         "Proposition XIV: Substance Monism — besides God, no substance can exist or be conceived."),
        ("e1p15", "E1P15", "proposition", "PROP. XV.", "Note.--Some assert that God",
         "Whatsoever is, is in God, and without God nothing can be, or be conceived.",
         "Proposition XV: Everything that exists is in God and conceived through God."),
    ]

    claims = []
    for cid, ref, kind, start_m, end_m, quote, summary in specs:
        raw_passage, passage_raw_start, _ = extract_between_with_span(part1, start_m, end_m, p1_start, search_from=0)
        passage_norm = normalize_ws(raw_passage)
        offset = passage_norm.find(quote)
        if offset == -1:
            raise ValueError(f"Quote not found verbatim in {cid}!\nQuote: {quote}\nPassage: {passage_norm}")
        rel_start, rel_end = norm_span_to_raw_span(raw_passage, offset, offset + len(quote))
        raw_char_start = passage_raw_start + rel_start
        raw_char_end = passage_raw_start + rel_end
        if normalize_ws(raw_corpus[raw_char_start:raw_char_end]) != quote:
            raise AssertionError(f"Raw span round-trip mismatch for {cid}!")
        claims.append({
            "id": cid,
            "module": "Part1Foundations",
            "sourceId": SOURCE_ID,
            "part": 1,
            "ref": ref,
            "kind": kind,
            "offset": offset,
            "rawCharStart": raw_char_start,
            "rawCharEnd": raw_char_end,
            "quote": quote,
            "passageText": passage_norm,
            "summary": summary,
        })

    # Part III & Part IV moral engine claims (conatus -> good/evil -> cooperation -> E4P72)
    # Each tuple: (id, part, src_text, src_base_offset, ref, kind, start_marker, end_marker, quote, summary)
    p34_specs = [
        ("e3p6", 3, part3, p3_start, "E3P6", "proposition", "PROP. VI.", "PROP. VII.",
         "Everything, in so far as it is in itself, endeavours to persist in its own being.",
         "Conatus principle: every thing strives to persevere in its own being (descriptive IS)."),
        ("e3p7", 3, part3, p3_start, "E3P7", "proposition", "PROP. VII.", "PROP. VIII.",
         "The endeavour, wherewith everything endeavours to persist in its own being, is nothing else but the actual essence of the thing in question.",
         "Conatus equals the actual essence of each thing."),
        ("e3p9_note", 3, part3, p3_start, "E3P9 Note", "note", "PROP. IX.", "PROP. X.",
         "in no case do we strive for, wish for, long for, or desire anything, because we deem it to be good, but on the other hand we deem a thing to be good, because we strive for it, wish for it, long for it, or desire it.",
         "Spinoza's value inversion: desire/conatus precedes and defines 'good'."),
        ("e4d1", 4, part4, p4_start, "E4D1", "definition", "I.  By good I mean", "II.  By evil I mean",
         "By good I mean that which we certainly know to be useful to us.",
         "Part IV Definition I: Good redefined as known utility to our conatus."),
        ("e4d2", 4, part4, p4_start, "E4D2", "definition", "II.  By evil I mean", "III.  Particular things",
         "By evil I mean that which we certainly know to be a hindrance to us in the attainment of any good.",
         "Part IV Definition II: Evil redefined as known hindrance to attaining good."),
        ("e4d8", 4, part4, p4_start, "E4D8", "definition", "VIII.  By virtue (virtus)", "AXIOM.",
         "By virtue (virtus) and power I mean the same thing",
         "Part IV Definition VIII: Virtue identified with power of acting from one's own nature."),
        ("e4p18_note", 4, part4, p4_start, "E4P18 Note", "note", "PROP. XVIII.", "PROP. XIX.",
         "the foundation of virtue is the endeavour to preserve one's own being",
         "E4P18 Note: Self-preservation is the foundation of virtue; we also require external things."),
        ("e4p18_ext", 4, part4, p4_start, "E4P18 Note (External)", "note", "PROP. XVIII.", "PROP. XIX.",
         "we can never arrive at doing without all external things for the preservation of our being or living",
         "E4P18 Note: Material survival preconditions depend on external finite things."),
        ("e4p20", 4, part4, p4_start, "E4P20", "proposition", "PROP. XX.", "PROP. XXI.",
         "The more every man endeavours, and is able to seek what is useful to him--in other words, to preserve his own being--the more is he endowed with virtue",
         "E4P20: Degree of virtue tracks ability and endeavour to preserve one's own being."),
        ("e4p21", 4, part4, p4_start, "E4P21", "proposition", "PROP. XXI.", "PROP. XXII.",
         "No one can desire to be blessed, to act rightly, and to live rightly, without at the same time wishing to be, act, and to live--in other words, to actually exist.",
         "E4P21: Actual survival is a strict precondition for acting rightly or knowing God."),
        ("e4p22_cor", 4, part4, p4_start, "E4P22 Cor.", "corollary", "PROP. XXII.", "PROP. XXIII.",
         "The effort for self--preservation is the first and only foundation of virtue.",
         "E4P22 Corollary: Self-preservation is the first and ONLY foundation of virtue."),
        ("e4p28", 4, part4, p4_start, "E4P28", "proposition", "PROP. XXVIII.", "PROP. XXIX.",
         "The mind's highest good is the knowledge of God, and the mind's highest virtue is to know God.",
         "E4P28: Highest good and highest virtue is knowledge of God."),
        ("e4p35", 4, part4, p4_start, "E4P35", "proposition", "PROP. XXXV.", "PROP. XXXVI.",
         "In so far only as men live in obedience to reason, do they always necessarily agree in nature.",
         "E4P35: Rational agents always necessarily agree in nature (cooperation theorem)."),
        ("e4p36", 4, part4, p4_start, "E4P36", "proposition", "PROP. XXXVI.", "PROP. XXXVII.",
         "The highest good of those who follow virtue is common to all, and therefore all can equally rejoice therein.",
         "E4P36: Non-rivalrous nature of the highest good (knowledge of God)."),
        ("e4p36_note", 4, part4, p4_start, "E4P36 Note", "note", "PROP. XXXVI.", "PROP. XXXVII.",
         "Someone may ask how it would be, if the highest good of those who follow after virtue were not common to all?",
         "E4P36 Note: Spinoza acknowledges scarcity/rivalry would create variance among rational agents."),
        ("e4p37", 4, part4, p4_start, "E4P37", "proposition", "PROP. XXXVII.", "PROP. XXXVIII.",
         "The good which every man, who follows after virtue, desires for himself he will also desire for other men",
         "E4P37: Universal benevolence derived from shared non-rivalrous highest good."),
        ("e4p72", 4, part4, p4_start, "E4P72", "proposition", "PROP. LXXII.", "PROP. LXXIII.",
         "The free man never acts fraudulently, but always in good faith.",
         "E4P72: Absolute prohibition against deception."),
        ("e4p72_death", 4, part4, p4_start, "E4P72 Scholium (mislabeled Proof in PG #3800)", "scholium", "PROP. LXXII.", "PROP. LXXIII.",
         "if reason persuaded him to act thus, it would persuade all men to act in a similar manner, in which case reason would persuade men not to agree in good faith to unite their forces, or to have laws in common",
         "E4P72 Scholium (mislabeled Proof in PG #3800): Universalization argument forbidding deception even to escape present death."),
    ]

    for cid, part_num, src_txt, src_base, ref, kind, start_m, end_m, quote, summary in p34_specs:
        raw_passage, passage_raw_start, _ = extract_between_with_span(src_txt, start_m, end_m, src_base, search_from=0)
        passage_norm = normalize_ws(raw_passage)
        offset = passage_norm.find(quote)
        if offset == -1:
            raise ValueError(f"Quote not found verbatim in {cid}!\nQuote: {quote}\nPassage: {passage_norm}")
        rel_start, rel_end = norm_span_to_raw_span(raw_passage, offset, offset + len(quote))
        raw_char_start = passage_raw_start + rel_start
        raw_char_end = passage_raw_start + rel_end
        if normalize_ws(raw_corpus[raw_char_start:raw_char_end]) != quote:
            raise AssertionError(f"Raw span round-trip mismatch for {cid}!")
        claims.append({
            "id": cid,
            "module": "Part3_4_Morality",
            "sourceId": SOURCE_ID,
            "part": part_num,
            "ref": ref,
            "kind": kind,
            "offset": offset,
            "rawCharStart": raw_char_start,
            "rawCharEnd": raw_char_end,
            "quote": quote,
            "passageText": passage_norm,
            "summary": summary,
        })

    source_entry = {
        "id": SOURCE_ID,
        "title": "Baruch Spinoza — The Ethics (Ethica, Ordine Geometrico Demonstrata)",
        "translator": "R. H. M. Elwes (1883), Project Gutenberg eBook #3800 (Public Domain)",
        "url": SOURCE_URL,
        "sha256": sha256,
        "bytes": len(raw_bytes),
    }

    manifest = {
        "schemaVersion": 1,
        "frozenAtUtc": frozen_at,
        "sources": [source_entry],
    }
    MANIFEST_PATH.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    snapshot = {
        "schemaVersion": 1,
        "frozenAtUtc": frozen_at,
        "edition": "Elwes 1883 (Project Gutenberg #3800)",
        "sources": [source_entry],
        "claims": claims,
    }
    SNAPSHOT_PATH.write_text(json.dumps(snapshot, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"WROTE {len(claims)} verbatim claims to {SNAPSHOT_PATH} (SHA256={sha256})")


if __name__ == "__main__":
    main()
