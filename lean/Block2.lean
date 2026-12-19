import Chain
import MarkedQ2
import MarkedR2

/-! Build one 7-step block from the two explicitly checked prefixes. -/
namespace Differential.Chain
open Splice
variable (s : Slice)
namespace Steps7

private def m1 : V (Fin 2) (Fin 1) s.X s.Y → s.X → ℚ :=
  start s.M MarkedQ2.M1 0 0
private theorem binary1 : Binary (m1 s) :=
  start_binary 0 0 s.binary MarkedQ2.binary1
private theorem rows1 : Rows (m1 s) :=
  start_rows 0 0 s.cols MarkedQ2.rows1
private theorem step1 : Step 2 s.M (m1 s) :=
  start_step s.M 0 0 MarkedQ2.bottom
private def s1 : Slice :=
  attach (r:=2) (by norm_num) s (m1 s) (binary1 s) (step1 s)
private theorem link1 : Next 2 s (s1 s) :=
  next_attach (r:=2) (by norm_num) s (m1 s) (binary1 s) (step1 s) (rows1 s)

private def m2 : V (Fin 5) (Fin 2) s.X s.Y → V (Fin 2) (Fin 1) s.X s.Y → ℚ :=
  upper s.M MarkedQ2.M2 MarkedR2.M1 0 0
private theorem binary2 : Binary (m2 s) :=
  upper_binary 0 0 s.binary MarkedQ2.binary2 MarkedR2.binary1
private theorem rows2 : Rows (m2 s) :=
  upper_rows s.M 0 0 MarkedQ2.rows2 MarkedR2.rows1
private theorem step2 : Step 2 (m1 s) (m2 s) :=
  first_step s.M 0 0 0 MarkedQ2.step2 MarkedR2.bottom MarkedQ2.mark2
private def s2 : Slice :=
  attach (r:=2) (by norm_num) (s1 s) (m2 s) (binary2 s) (step2 s)
private theorem link2 : Next 2 (s1 s) (s2 s) :=
  next_attach (r:=2) (by norm_num) (s1 s) (m2 s) (binary2 s) (step2 s) (rows2 s)

private def m3 : V (Fin 10) (Fin 5) s.X s.Y → V (Fin 5) (Fin 2) s.X s.Y → ℚ :=
  lower s.M MarkedQ2.M3 MarkedR2.M2 0 0
private theorem binary3 : Binary (m3 s) :=
  lower_binary 0 0 s.binary MarkedQ2.binary3 MarkedR2.binary2
private theorem rows3 : Rows (m3 s) :=
  lower_rows s.M 0 0 MarkedQ2.rows3 MarkedR2.rows2
private theorem step3 : Step 2 (m2 s) (m3 s) :=
  even_step s.M 0 0 0 MarkedQ2.step3 MarkedR2.step2 MarkedR2.mark2
private def s3 : Slice :=
  attach (r:=2) (by norm_num) (s2 s) (m3 s) (binary3 s) (step3 s)
private theorem link3 : Next 2 (s2 s) (s3 s) :=
  next_attach (r:=2) (by norm_num) (s2 s) (m3 s) (binary3 s) (step3 s) (rows3 s)

private def m4 : V (Fin 21) (Fin 10) s.X s.Y → V (Fin 10) (Fin 5) s.X s.Y → ℚ :=
  upper s.M MarkedQ2.M4 MarkedR2.M3 0 0
private theorem binary4 : Binary (m4 s) :=
  upper_binary 0 0 s.binary MarkedQ2.binary4 MarkedR2.binary3
private theorem rows4 : Rows (m4 s) :=
  upper_rows s.M 0 0 MarkedQ2.rows4 MarkedR2.rows3
private theorem step4 : Step 2 (m3 s) (m4 s) :=
  odd_step s.M 0 0 0 MarkedQ2.step4 MarkedR2.step3 MarkedQ2.mark4
private def s4 : Slice :=
  attach (r:=2) (by norm_num) (s3 s) (m4 s) (binary4 s) (step4 s)
private theorem link4 : Next 2 (s3 s) (s4 s) :=
  next_attach (r:=2) (by norm_num) (s3 s) (m4 s) (binary4 s) (step4 s) (rows4 s)

private def m5 : V (Fin 40) (Fin 21) s.X s.Y → V (Fin 21) (Fin 10) s.X s.Y → ℚ :=
  lower s.M MarkedQ2.M5 MarkedR2.M4 0 0
private theorem binary5 : Binary (m5 s) :=
  lower_binary 0 0 s.binary MarkedQ2.binary5 MarkedR2.binary4
private theorem rows5 : Rows (m5 s) :=
  lower_rows s.M 0 0 MarkedQ2.rows5 MarkedR2.rows4
private theorem step5 : Step 2 (m4 s) (m5 s) :=
  even_step s.M 0 0 0 MarkedQ2.step5 MarkedR2.step4 MarkedR2.mark4
private def s5 : Slice :=
  attach (r:=2) (by norm_num) (s4 s) (m5 s) (binary5 s) (step5 s)
private theorem link5 : Next 2 (s4 s) (s5 s) :=
  next_attach (r:=2) (by norm_num) (s4 s) (m5 s) (binary5 s) (step5 s) (rows5 s)

private def m6 : V (Fin 101) (Fin 52) s.X s.Y → V (Fin 40) (Fin 21) s.X s.Y → ℚ :=
  upper s.M MarkedQ2.M6 MarkedR2.M5 0 0
private theorem binary6 : Binary (m6 s) :=
  upper_binary 0 0 s.binary MarkedQ2.binary6 MarkedR2.binary5
private theorem rows6 : Rows (m6 s) :=
  upper_rows s.M 0 0 MarkedQ2.rows6 MarkedR2.rows5
private theorem step6 : Step 2 (m5 s) (m6 s) :=
  odd_step s.M 0 0 0 MarkedQ2.step6 MarkedR2.step5 MarkedQ2.mark6
private def s6 : Slice :=
  attach (r:=2) (by norm_num) (s5 s) (m6 s) (binary6 s) (step6 s)
private theorem link6 : Next 2 (s5 s) (s6 s) :=
  next_attach (r:=2) (by norm_num) (s5 s) (m6 s) (binary6 s) (step6 s) (rows6 s)

private def m7 : V (Fin 201) (Fin 105) s.X s.Y → V (Fin 101) (Fin 52) s.X s.Y → ℚ :=
  lower s.M MarkedQ2.M7 MarkedR2.M6 0 0
private theorem binary7 : Binary (m7 s) :=
  lower_binary 0 0 s.binary MarkedQ2.binary7 MarkedR2.binary6
private theorem rows7 : Rows (m7 s) :=
  lower_rows s.M 0 0 MarkedQ2.rows7 MarkedR2.rows6
private theorem step7 : Step 2 (m6 s) (m7 s) :=
  even_step s.M 0 0 0 MarkedQ2.step7 MarkedR2.step6 MarkedR2.mark6
private def s7 : Slice :=
  attach (r:=2) (by norm_num) (s6 s) (m7 s) (binary7 s) (step7 s)
private theorem link7 : Next 2 (s6 s) (s7 s) :=
  next_attach (r:=2) (by norm_num) (s6 s) (m7 s) (binary7 s) (step7 s) (rows7 s)

private def path : ℕ → Slice
  | 0 => s
  | 1 => (s1 s)
  | 2 => (s2 s)
  | 3 => (s3 s)
  | 4 => (s4 s)
  | 5 => (s5 s)
  | 6 => (s6 s)
  | 7 => (s7 s)
  | _ => s

end Steps7
open Steps7

def seven : Block 2 7 s where
  path := path s
  zero := rfl
  step := by
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact link1 s
    · exact link2 s
    · exact link3 s
    · exact link4 s
    · exact link5 s
    · exact link6 s
    · exact link7 s

theorem seven_size4 : size ((seven s).path 4) =
    21 * size s + 10 * Fintype.card s.Y := by
  change Fintype.card (V (Fin 21) (Fin 10) s.X s.Y) = _
  simp only [size, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem seven_size5 : size ((seven s).path 5) =
    40 * size s + 21 * Fintype.card s.Y := by
  change Fintype.card (V (Fin 40) (Fin 21) s.X s.Y) = _
  simp only [size, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem seven_size6 : size ((seven s).path 6) =
    101 * size s + 52 * Fintype.card s.Y := by
  change Fintype.card (V (Fin 101) (Fin 52) s.X s.Y) = _
  simp only [size, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem seven_size7 : size ((seven s).path 7) =
    201 * size s + 105 * Fintype.card s.Y := by
  change Fintype.card (V (Fin 201) (Fin 105) s.X s.Y) = _
  simp only [size, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem seven_prev : Fintype.card ((seven s).path 7).Y = size ((seven s).path 6) := rfl

end Differential.Chain
