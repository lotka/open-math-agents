import OMAReductions.R_oeis_a086552_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! A prime witness for each of the first 25 integers. Lean checks both primality claims. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a086552_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by norm_num⟩
