import Chain
import MarkedQ
import MarkedR

/-! Build one 12-step block from the two explicitly checked prefixes. -/
namespace Differential.Chain
open Splice
variable (s : Slice)
namespace Steps12

private def m1 : V (Fin 1) (Fin 1) s.X s.Y → s.X → ℚ :=
  start s.M MarkedQ.M1 0 0
private theorem binary1 : Binary (m1 s) :=
  start_binary 0 0 s.binary MarkedQ.binary1
private theorem rows1 : Rows (m1 s) :=
  start_rows 0 0 s.cols MarkedQ.rows1
private theorem step1 : Step 1 s.M (m1 s) :=
  start_step s.M 0 0 MarkedQ.bottom
private def s1 : Slice :=
  attach (r:=1) (by norm_num) s (m1 s) (binary1 s) (step1 s)
private theorem link1 : Next 1 s (s1 s) :=
  next_attach (r:=1) (by norm_num) s (m1 s) (binary1 s) (step1 s) (rows1 s)

private def m2 : V (Fin 2) (Fin 1) s.X s.Y → V (Fin 1) (Fin 1) s.X s.Y → ℚ :=
  upper s.M MarkedQ.M2 MarkedR.M1 0 0
private theorem binary2 : Binary (m2 s) :=
  upper_binary 0 0 s.binary MarkedQ.binary2 MarkedR.binary1
private theorem rows2 : Rows (m2 s) :=
  upper_rows s.M 0 0 MarkedQ.rows2 MarkedR.rows1
private theorem step2 : Step 1 (m1 s) (m2 s) :=
  first_step s.M 0 0 0 MarkedQ.step2 MarkedR.bottom MarkedQ.mark2
private def s2 : Slice :=
  attach (r:=1) (by norm_num) (s1 s) (m2 s) (binary2 s) (step2 s)
private theorem link2 : Next 1 (s1 s) (s2 s) :=
  next_attach (r:=1) (by norm_num) (s1 s) (m2 s) (binary2 s) (step2 s) (rows2 s)

private def m3 : V (Fin 3) (Fin 2) s.X s.Y → V (Fin 2) (Fin 1) s.X s.Y → ℚ :=
  lower s.M MarkedQ.M3 MarkedR.M2 0 0
private theorem binary3 : Binary (m3 s) :=
  lower_binary 0 0 s.binary MarkedQ.binary3 MarkedR.binary2
private theorem rows3 : Rows (m3 s) :=
  lower_rows s.M 0 0 MarkedQ.rows3 MarkedR.rows2
private theorem step3 : Step 1 (m2 s) (m3 s) :=
  even_step s.M 0 0 0 MarkedQ.step3 MarkedR.step2 MarkedR.mark2
private def s3 : Slice :=
  attach (r:=1) (by norm_num) (s2 s) (m3 s) (binary3 s) (step3 s)
private theorem link3 : Next 1 (s2 s) (s3 s) :=
  next_attach (r:=1) (by norm_num) (s2 s) (m3 s) (binary3 s) (step3 s) (rows3 s)

private def m4 : V (Fin 5) (Fin 3) s.X s.Y → V (Fin 3) (Fin 2) s.X s.Y → ℚ :=
  upper s.M MarkedQ.M4 MarkedR.M3 0 0
private theorem binary4 : Binary (m4 s) :=
  upper_binary 0 0 s.binary MarkedQ.binary4 MarkedR.binary3
private theorem rows4 : Rows (m4 s) :=
  upper_rows s.M 0 0 MarkedQ.rows4 MarkedR.rows3
private theorem step4 : Step 1 (m3 s) (m4 s) :=
  odd_step s.M 0 0 0 MarkedQ.step4 MarkedR.step3 MarkedQ.mark4
private def s4 : Slice :=
  attach (r:=1) (by norm_num) (s3 s) (m4 s) (binary4 s) (step4 s)
private theorem link4 : Next 1 (s3 s) (s4 s) :=
  next_attach (r:=1) (by norm_num) (s3 s) (m4 s) (binary4 s) (step4 s) (rows4 s)

private def m5 : V (Fin 7) (Fin 5) s.X s.Y → V (Fin 5) (Fin 3) s.X s.Y → ℚ :=
  lower s.M MarkedQ.M5 MarkedR.M4 0 0
private theorem binary5 : Binary (m5 s) :=
  lower_binary 0 0 s.binary MarkedQ.binary5 MarkedR.binary4
private theorem rows5 : Rows (m5 s) :=
  lower_rows s.M 0 0 MarkedQ.rows5 MarkedR.rows4
private theorem step5 : Step 1 (m4 s) (m5 s) :=
  even_step s.M 0 0 0 MarkedQ.step5 MarkedR.step4 MarkedR.mark4
private def s5 : Slice :=
  attach (r:=1) (by norm_num) (s4 s) (m5 s) (binary5 s) (step5 s)
private theorem link5 : Next 1 (s4 s) (s5 s) :=
  next_attach (r:=1) (by norm_num) (s4 s) (m5 s) (binary5 s) (step5 s) (rows5 s)

private def m6 : V (Fin 11) (Fin 7) s.X s.Y → V (Fin 7) (Fin 5) s.X s.Y → ℚ :=
  upper s.M MarkedQ.M6 MarkedR.M5 0 0
private theorem binary6 : Binary (m6 s) :=
  upper_binary 0 0 s.binary MarkedQ.binary6 MarkedR.binary5
private theorem rows6 : Rows (m6 s) :=
  upper_rows s.M 0 0 MarkedQ.rows6 MarkedR.rows5
private theorem step6 : Step 1 (m5 s) (m6 s) :=
  odd_step s.M 0 0 0 MarkedQ.step6 MarkedR.step5 MarkedQ.mark6
private def s6 : Slice :=
  attach (r:=1) (by norm_num) (s5 s) (m6 s) (binary6 s) (step6 s)
private theorem link6 : Next 1 (s5 s) (s6 s) :=
  next_attach (r:=1) (by norm_num) (s5 s) (m6 s) (binary6 s) (step6 s) (rows6 s)

private def m7 : V (Fin 16) (Fin 11) s.X s.Y → V (Fin 11) (Fin 7) s.X s.Y → ℚ :=
  lower s.M MarkedQ.M7 MarkedR.M6 0 0
private theorem binary7 : Binary (m7 s) :=
  lower_binary 0 0 s.binary MarkedQ.binary7 MarkedR.binary6
private theorem rows7 : Rows (m7 s) :=
  lower_rows s.M 0 0 MarkedQ.rows7 MarkedR.rows6
private theorem step7 : Step 1 (m6 s) (m7 s) :=
  even_step s.M 0 0 0 MarkedQ.step7 MarkedR.step6 MarkedR.mark6
private def s7 : Slice :=
  attach (r:=1) (by norm_num) (s6 s) (m7 s) (binary7 s) (step7 s)
private theorem link7 : Next 1 (s6 s) (s7 s) :=
  next_attach (r:=1) (by norm_num) (s6 s) (m7 s) (binary7 s) (step7 s) (rows7 s)

private def m8 : V (Fin 23) (Fin 16) s.X s.Y → V (Fin 16) (Fin 11) s.X s.Y → ℚ :=
  upper s.M MarkedQ.M8 MarkedR.M7 0 0
private theorem binary8 : Binary (m8 s) :=
  upper_binary 0 0 s.binary MarkedQ.binary8 MarkedR.binary7
private theorem rows8 : Rows (m8 s) :=
  upper_rows s.M 0 0 MarkedQ.rows8 MarkedR.rows7
private theorem step8 : Step 1 (m7 s) (m8 s) :=
  odd_step s.M 0 0 0 MarkedQ.step8 MarkedR.step7 MarkedQ.mark8
private def s8 : Slice :=
  attach (r:=1) (by norm_num) (s7 s) (m8 s) (binary8 s) (step8 s)
private theorem link8 : Next 1 (s7 s) (s8 s) :=
  next_attach (r:=1) (by norm_num) (s7 s) (m8 s) (binary8 s) (step8 s) (rows8 s)

private def m9 : V (Fin 33) (Fin 24) s.X s.Y → V (Fin 23) (Fin 16) s.X s.Y → ℚ :=
  lower s.M MarkedQ.M9 MarkedR.M8 0 0
private theorem binary9 : Binary (m9 s) :=
  lower_binary 0 0 s.binary MarkedQ.binary9 MarkedR.binary8
private theorem rows9 : Rows (m9 s) :=
  lower_rows s.M 0 0 MarkedQ.rows9 MarkedR.rows8
private theorem step9 : Step 1 (m8 s) (m9 s) :=
  even_step s.M 0 0 0 MarkedQ.step9 MarkedR.step8 MarkedR.mark8
private def s9 : Slice :=
  attach (r:=1) (by norm_num) (s8 s) (m9 s) (binary9 s) (step9 s)
private theorem link9 : Next 1 (s8 s) (s9 s) :=
  next_attach (r:=1) (by norm_num) (s8 s) (m9 s) (binary9 s) (step9 s) (rows9 s)

private def m10 : V (Fin 47) (Fin 34) s.X s.Y → V (Fin 33) (Fin 24) s.X s.Y → ℚ :=
  upper s.M MarkedQ.M10 MarkedR.M9 0 0
private theorem binary10 : Binary (m10 s) :=
  upper_binary 0 0 s.binary MarkedQ.binary10 MarkedR.binary9
private theorem rows10 : Rows (m10 s) :=
  upper_rows s.M 0 0 MarkedQ.rows10 MarkedR.rows9
private theorem step10 : Step 1 (m9 s) (m10 s) :=
  odd_step s.M 0 0 0 MarkedQ.step10 MarkedR.step9 MarkedQ.mark10
private def s10 : Slice :=
  attach (r:=1) (by norm_num) (s9 s) (m10 s) (binary10 s) (step10 s)
private theorem link10 : Next 1 (s9 s) (s10 s) :=
  next_attach (r:=1) (by norm_num) (s9 s) (m10 s) (binary10 s) (step10 s) (rows10 s)

private def m11 : V (Fin 80) (Fin 58) s.X s.Y → V (Fin 47) (Fin 34) s.X s.Y → ℚ :=
  lower s.M MarkedQ.M11 MarkedR.M10 0 0
private theorem binary11 : Binary (m11 s) :=
  lower_binary 0 0 s.binary MarkedQ.binary11 MarkedR.binary10
private theorem rows11 : Rows (m11 s) :=
  lower_rows s.M 0 0 MarkedQ.rows11 MarkedR.rows10
private theorem step11 : Step 1 (m10 s) (m11 s) :=
  even_step s.M 0 0 0 MarkedQ.step11 MarkedR.step10 MarkedR.mark10
private def s11 : Slice :=
  attach (r:=1) (by norm_num) (s10 s) (m11 s) (binary11 s) (step11 s)
private theorem link11 : Next 1 (s10 s) (s11 s) :=
  next_attach (r:=1) (by norm_num) (s10 s) (m11 s) (binary11 s) (step11 s) (rows11 s)

private def m12 : V (Fin 112) (Fin 82) s.X s.Y → V (Fin 80) (Fin 58) s.X s.Y → ℚ :=
  upper s.M MarkedQ.M12 MarkedR.M11 0 0
private theorem binary12 : Binary (m12 s) :=
  upper_binary 0 0 s.binary MarkedQ.binary12 MarkedR.binary11
private theorem rows12 : Rows (m12 s) :=
  upper_rows s.M 0 0 MarkedQ.rows12 MarkedR.rows11
private theorem step12 : Step 1 (m11 s) (m12 s) :=
  odd_step s.M 0 0 0 MarkedQ.step12 MarkedR.step11 MarkedQ.mark12
private def s12 : Slice :=
  attach (r:=1) (by norm_num) (s11 s) (m12 s) (binary12 s) (step12 s)
private theorem link12 : Next 1 (s11 s) (s12 s) :=
  next_attach (r:=1) (by norm_num) (s11 s) (m12 s) (binary12 s) (step12 s) (rows12 s)

private def path : ℕ → Slice
  | 0 => s
  | 1 => (s1 s)
  | 2 => (s2 s)
  | 3 => (s3 s)
  | 4 => (s4 s)
  | 5 => (s5 s)
  | 6 => (s6 s)
  | 7 => (s7 s)
  | 8 => (s8 s)
  | 9 => (s9 s)
  | 10 => (s10 s)
  | 11 => (s11 s)
  | 12 => (s12 s)
  | _ => s

end Steps12
open Steps12

def twelve : Block 1 12 s where
  path := path s
  zero := rfl
  step := by
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact link1 s
    · exact link2 s
    · exact link3 s
    · exact link4 s
    · exact link5 s
    · exact link6 s
    · exact link7 s
    · exact link8 s
    · exact link9 s
    · exact link10 s
    · exact link11 s
    · exact link12 s

theorem twelve_size10 : size ((twelve s).path 10) =
    47 * size s + 34 * Fintype.card s.Y := by
  change Fintype.card (V (Fin 47) (Fin 34) s.X s.Y) = _
  simp only [size, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem twelve_size11 : size ((twelve s).path 11) =
    80 * size s + 58 * Fintype.card s.Y := by
  change Fintype.card (V (Fin 80) (Fin 58) s.X s.Y) = _
  simp only [size, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem twelve_size12 : size ((twelve s).path 12) =
    112 * size s + 82 * Fintype.card s.Y := by
  change Fintype.card (V (Fin 112) (Fin 82) s.X s.Y) = _
  simp only [size, V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem twelve_prev : Fintype.card ((twelve s).path 12).Y = size ((twelve s).path 11) := rfl

end Differential.Chain
