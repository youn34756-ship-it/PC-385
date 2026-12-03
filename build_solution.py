"""Assemble the comparator input using an authorized local copy of PC-385."""

import argparse
from pathlib import Path

MODULES = (
    "Memory", "Detector", "Sectors", "OneUse", "Bath", "Readout", "Records",
    "Outcome", "Rate", "Trials", "Blocks", "Bounds", "Conclusion",
)
PROOF = """by
  refine ⟨1/4,1/100,1/256,1/768,by norm_num,by norm_num,by norm_num,by norm_num,
    (by simpa only [add_comm (1/100 : ℝ) 1] using PC385.rate_margin),999999,?_⟩
  intro n hn
  exact PC385.verified_protocol n (by omega)
"""


def assemble(challenge: Path) -> str:
    template = challenge.read_text(encoding="utf-8")
    start = template.index("open QuantumIllumination in\n")
    declarations, statement = template[:start], template[start:]
    if "theorem adaptive_beats_parallel_bound" not in statement or not statement.rstrip().endswith(":= by sorry"):
        raise ValueError("Expected the PC-385 theorem template")
    sections = [declarations.rstrip() + "\nend\n"]
    for name in MODULES:
        source = Path(__file__).with_name(name + ".lean").read_text(encoding="utf-8")
        lines = [line for line in source.splitlines() if not line.startswith(("import ", "#print axioms "))]
        body = "\n".join(lines).strip()
        if "noncomputable section" in lines:
            body += "\nend"
        sections.append("section\n" + body + "\nend\n")
    sections.append(statement.rstrip().removesuffix("by sorry") + PROOF)
    return "\n".join(sections)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("challenge", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(assemble(args.challenge).encode("utf-8"))
