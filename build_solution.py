"""Assemble the standalone PC-385 comparator input from the proof modules."""

import argparse
from pathlib import Path

MODULES = (
    "Memory", "Detector", "Sectors", "OneUse", "Bath", "Readout", "Records",
    "Outcome", "Rate", "Trials", "Blocks", "Bounds", "Conclusion",
)
TARGET = """open QuantumIllumination in
theorem adaptive_beats_parallel_bound :
    ∃ (r b u e : ℝ), 0 < r ∧ r < 1 ∧ 0 < b ∧ 0 < u ∧
      -u * Real.log (1-r/(b+1)) < e ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (p : AdaptiveProtocol n)
        (h₀ : HypothesisRun p 0 b u) (h₁ : HypothesisRun p r b u),
        equalPriorError h₀ h₁ ≤ ENNReal.ofReal (Real.exp (-((n+1 : ℕ) : ℝ)*e)) := by
  refine ⟨1/4,1/100,1/256,1/768,by norm_num,by norm_num,by norm_num,by norm_num,
    (by simpa only [add_comm (1/100 : ℝ) 1] using PC385.rate_margin),999999,?_⟩
  intro n hn
  exact PC385.verified_protocol n (by omega)
"""


def assemble() -> str:
    sections = [Path(__file__).with_name("Model.lean").read_text(encoding="utf-8")]
    for name in MODULES:
        source = Path(__file__).with_name(name + ".lean").read_text(encoding="utf-8")
        lines = [line for line in source.splitlines() if not line.startswith(("import ", "#print axioms "))]
        body = "\n".join(lines).strip()
        if "noncomputable section" in lines:
            body += "\nend"
        sections.append("section\n" + body + "\nend\n")
    sections.append(TARGET)
    return "\n".join(sections)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(assemble().encode("utf-8"))
