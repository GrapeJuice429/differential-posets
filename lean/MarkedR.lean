import Masks

/-! Binary incidence data for the marked prefix R.
Row and column bit strings use the least significant bit first.
All tests use kernel reduction. No native decision procedure is used. -/

namespace Differential.MarkedR
open Masks
set_option maxRecDepth 20000
set_option maxHeartbeats 50000000

/- Rank 1, with 1 vertices above 1. -/
private def a1 : ℕ := 0x1
private def t1 : ℕ := 0x1
def M1 : Fin 1 → Fin 1 → ℚ := mat a1
theorem binary1 (i : Fin 1) (j : Fin 1) : M1 i j = 0 ∨ M1 i j = 1 := mat_binary a1 i j
private theorem tr1 : transTest 1 1 a1 t1 = true := by decide +kernel
theorem rows1 : ∀ i : Fin 1, ∃ j : Fin 1, M1 i j = 1 :=
  mat_rows (n:=1) (m:=1) (a:=a1) (by decide +kernel)
theorem bottom (i j : Fin 1) : (∑ w, M1 w i * M1 w j) = if i = j then (1:ℚ) else 0 := by
  have h (w : Fin 1) (x : Fin 1) : M1 w x = 1 := by
    obtain ⟨y, hy⟩ := rows1 w
    rw [Subsingleton.elim x y]; exact hy
  simp [h, Subsingleton.elim i j]

/- Rank 2, with 2 vertices above 1. -/
private def a2 : ℕ := 0x3
private def t2 : ℕ := 0x3
def M2 : Fin 2 → Fin 1 → ℚ := mat a2
theorem binary2 (i : Fin 2) (j : Fin 1) : M2 i j = 0 ∨ M2 i j = 1 := mat_binary a2 i j
private theorem tr2 : transTest 1 2 a2 t2 = true := by decide +kernel
theorem rows2 : ∀ i : Fin 2, ∃ j : Fin 1, M2 i j = 1 :=
  mat_rows (n:=1) (m:=2) (a:=a2) (by decide +kernel)
private theorem test2 : stepTest 1 1 1 2 a1 t2 = true := by decide +kernel
theorem step2 (i j : Fin 1) : (∑ w, M2 w i * M2 w j) =
    (∑ v, M1 i v * M1 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr2 test2 i j
theorem mark2 (i : Fin 1) : M2 0 i = M1 i 0 := by
  unfold M2 M1
  rw [mat_trans tr1]
  exact congrArg (fun x => value x i) (show row 1 a2 0 = row 1 t1 0 by decide +kernel)

/- Rank 3, with 3 vertices above 2. -/
private def a3 : ℕ := 0x27
private def t3 : ℕ := 0x2B
def M3 : Fin 3 → Fin 2 → ℚ := mat a3
theorem binary3 (i : Fin 3) (j : Fin 2) : M3 i j = 0 ∨ M3 i j = 1 := mat_binary a3 i j
private theorem tr3 : transTest 2 3 a3 t3 = true := by decide +kernel
theorem rows3 : ∀ i : Fin 3, ∃ j : Fin 2, M3 i j = 1 :=
  mat_rows (n:=2) (m:=3) (a:=a3) (by decide +kernel)
private theorem test3 : stepTest 1 1 2 3 a2 t3 = true := by decide +kernel
theorem step3 (i j : Fin 2) : (∑ w, M3 w i * M3 w j) =
    (∑ v, M2 i v * M2 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr3 test3 i j

/- Rank 4, with 5 vertices above 3. -/
private def a4 : ℕ := 0x446B
private def t4 : ℕ := 0x4927
def M4 : Fin 5 → Fin 3 → ℚ := mat a4
theorem binary4 (i : Fin 5) (j : Fin 3) : M4 i j = 0 ∨ M4 i j = 1 := mat_binary a4 i j
private theorem tr4 : transTest 3 5 a4 t4 = true := by decide +kernel
theorem rows4 : ∀ i : Fin 5, ∃ j : Fin 3, M4 i j = 1 :=
  mat_rows (n:=3) (m:=5) (a:=a4) (by decide +kernel)
private theorem test4 : stepTest 1 2 3 5 a3 t4 = true := by decide +kernel
theorem step4 (i j : Fin 3) : (∑ w, M4 w i * M4 w j) =
    (∑ v, M3 i v * M3 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr4 test4 i j
theorem mark4 (i : Fin 3) : M4 0 i = M3 i 0 := by
  unfold M4 M3
  rw [mat_trans tr3]
  exact congrArg (fun x => value x i) (show row 3 a4 0 = row 3 t3 0 by decide +kernel)

/- Rank 5, with 7 vertices above 5. -/
private def a5 : ℕ := 0x4112324A3
private def t5 : ℕ := 0x504828C87
def M5 : Fin 7 → Fin 5 → ℚ := mat a5
theorem binary5 (i : Fin 7) (j : Fin 5) : M5 i j = 0 ∨ M5 i j = 1 := mat_binary a5 i j
private theorem tr5 : transTest 5 7 a5 t5 = true := by decide +kernel
theorem rows5 : ∀ i : Fin 7, ∃ j : Fin 5, M5 i j = 1 :=
  mat_rows (n:=5) (m:=7) (a:=a5) (by decide +kernel)
private theorem test5 : stepTest 1 3 5 7 a4 t5 = true := by decide +kernel
theorem step5 (i j : Fin 5) : (∑ w, M5 w i * M5 w j) =
    (∑ v, M4 i v * M4 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr5 test5 i j

/- Rank 6, with 11 vertices above 7. -/
private def a6 : ℕ := 0x1010040540C241444487
private def t6 : ℕ := 0x11010806405444444807
def M6 : Fin 11 → Fin 7 → ℚ := mat a6
theorem binary6 (i : Fin 11) (j : Fin 7) : M6 i j = 0 ∨ M6 i j = 1 := mat_binary a6 i j
private theorem tr6 : transTest 7 11 a6 t6 = true := by decide +kernel
theorem rows6 : ∀ i : Fin 11, ∃ j : Fin 7, M6 i j = 1 :=
  mat_rows (n:=7) (m:=11) (a:=a6) (by decide +kernel)
private theorem test6 : stepTest 1 5 7 11 a5 t6 = true := by decide +kernel
theorem step6 (i j : Fin 7) : (∑ w, M6 w i * M6 w j) =
    (∑ v, M5 i v * M5 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr6 test6 i j
theorem mark6 (i : Fin 7) : M6 0 i = M5 i 0 := by
  unfold M6 M5
  rw [mat_trans tr5]
  exact congrArg (fun x => value x i) (show row 7 a6 0 = row 7 t5 0 by decide +kernel)

/- Rank 7, with 16 vertices above 11. -/
private def a7 : ℕ := 0x80080080010005100302101100A02208100A0988880B
private def t7 : ℕ := 0x840041002002009006200244110200C1002C0805001B
def M7 : Fin 16 → Fin 11 → ℚ := mat a7
theorem binary7 (i : Fin 16) (j : Fin 11) : M7 i j = 0 ∨ M7 i j = 1 := mat_binary a7 i j
private theorem tr7 : transTest 11 16 a7 t7 = true := by decide +kernel
theorem rows7 : ∀ i : Fin 16, ∃ j : Fin 11, M7 i j = 1 :=
  mat_rows (n:=11) (m:=16) (a:=a7) (by decide +kernel)
private theorem test7 : stepTest 1 7 11 16 a6 t7 = true := by decide +kernel
theorem step7 (i j : Fin 11) : (∑ w, M7 w i * M7 w j) =
    (∑ v, M6 i v * M6 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr7 test7 i j

/- Rank 8, with 24 vertices above 16. -/
private def a8 : ℕ := 0x8000400020000400002000100008840041001100024000C0009008040204200210020102080100810620002C0045001B
private def t8 : ℕ := 0x81000040800020010000408000042011000800220800C04000181000300208000C0408010200050006060001C1000033
def M8 : Fin 24 → Fin 16 → ℚ := mat a8
theorem binary8 (i : Fin 24) (j : Fin 16) : M8 i j = 0 ∨ M8 i j = 1 := mat_binary a8 i j
private theorem tr8 : transTest 16 24 a8 t8 = true := by decide +kernel
theorem rows8 : ∀ i : Fin 24, ∃ j : Fin 16, M8 i j = 1 :=
  mat_rows (n:=16) (m:=24) (a:=a8) (by decide +kernel)
private theorem test8 : stepTest 1 11 16 24 a7 t8 = true := by decide +kernel
theorem step8 (i j : Fin 16) : (∑ w, M8 w i * M8 w j) =
    (∑ v, M7 i v * M7 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr8 test8 i j
theorem mark8 (i : Fin 16) : M8 0 i = M7 i 0 := by
  unfold M8 M7
  rw [mat_trans tr7]
  exact congrArg (fun x => value x i) (show row 16 a8 0 = row 16 t7 0 by decide +kernel)

/- Rank 9, with 34 vertices above 24. -/
private def a9 : ℕ := 0x80000040000020000010000002000001000000010000008081000040800000C00000300004080000180000060020010000408000804000404000042000003008000800200808000404000111000800020C0022020010120004060001C1000811020005000023
private def t9 : ℕ := 0x808000001010000002001000004000010000000500000200200080000008120001000060400000082800000100210000500020000C0001000084010000200300080400080100800200001800800001800400002024000006600000004920000001C40000020F
def M9 : Fin 34 → Fin 24 → ℚ := mat a9
theorem binary9 (i : Fin 34) (j : Fin 24) : M9 i j = 0 ∨ M9 i j = 1 := mat_binary a9 i j
private theorem tr9 : transTest 24 34 a9 t9 = true := by decide +kernel
theorem rows9 : ∀ i : Fin 34, ∃ j : Fin 24, M9 i j = 1 :=
  mat_rows (n:=24) (m:=34) (a:=a9) (by decide +kernel)
private theorem test9 : stepTest 1 16 24 34 a8 t9 = true := by decide +kernel
theorem step9 (i j : Fin 24) : (∑ w, M9 w i * M9 w j) =
    (∑ v, M8 i v * M8 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr9 test9 i j

/- Rank 10, with 58 vertices above 34. -/
private def a10 : ℕ := 0x8000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001808000001010000002001000004000010000000500000200200080000008120001000060400000082800000100210000500020000C0001000084010000200300080400080100800200001800800001800400002024000006600000004920000001C40000020F
private def t10 : ℕ := 0x800000002000001000000004000002000000008000004000000010000008000000008000010000000010000020000000000400040000000000800080000020400000100000040800000200000003000000400000003000000800000102000001000000018000002000000018000004000020010000008000001020000010000008040000020000010100000040000004200000080000000C000001000080008000002000008020000004000800040000008001000040000010011000800000020000083000000040002202000000080004048000000100004060000000200007040000000400081100000000808001400000001000023
def M10 : Fin 58 → Fin 34 → ℚ := mat a10
theorem binary10 (i : Fin 58) (j : Fin 34) : M10 i j = 0 ∨ M10 i j = 1 := mat_binary a10 i j
private theorem tr10 : transTest 34 58 a10 t10 = true := by decide +kernel
theorem rows10 : ∀ i : Fin 58, ∃ j : Fin 34, M10 i j = 1 :=
  mat_rows (n:=34) (m:=58) (a:=a10) (by decide +kernel)
private theorem test10 : stepTest 1 24 34 58 a9 t10 = true := by decide +kernel
theorem step10 (i j : Fin 34) : (∑ w, M10 w i * M10 w j) =
    (∑ v, M9 i v * M9 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr10 test10 i j
theorem mark10 (i : Fin 34) : M10 0 i = M9 i 0 := by
  unfold M10 M9
  rw [mat_trans tr9]
  exact congrArg (fun x => value x i) (show row 34 a10 0 = row 34 t9 0 by decide +kernel)

/- Rank 11, with 82 vertices above 58. -/
private def a11 : ℕ := 0x8000002000000020000000100000000000020400000100000040000000400000002000000000000408000000400000004000001000000008000000000000060000008000000040000020000000080000000000000600000100000800000000400000001000000000008004000002000000400000008000000020000000000004080000008000000080000020000000100000000000000C000000800002000000002000000020000000000020080000010002000000000040000000400000000020001000000200040000000000800000004000000000400018000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000200000000000000400000000000000800000000000000100000000000000200000000000000400000000000000400000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000004000000000000002000000000000000010000000000000002800000002000001000000004000002000000008000004000000010000008000000008000010000000010000020000000000400040000000000800020000000300000040000000300000080000010200000010000008040000020000010100000040000004200000040002000200000010011000800000020000083000000040002202000000080004048000000100004060000000200007040000000400081100000000808001400000001000023
private def t11 : ℕ := 0x2000000200000000000004000000400000000000008000000800000000000010000001000000000000020000002000000000000040000004000000000000080000008000000000000100000010000C0000000000000000000060000000000000000000000000000200000020000000000000400000040000000000000800000080000C00000000000000000000600000000000000000000300000000000000000000180000000000000000000000000100000010000000000000200000020000000000000400000040000003000000000000000000000000002000000200000006000000000000000000003000000000000000000001800000000000000000000000100000010000000000000200000020000000000000400000040000000000000800000080000000000001000000100000000000002000000200000000000004000000400000000000008000000800000000000010000001A0000000000000200000050000000000000400000000A0000000000080000000000000000008100100000000A0000000000080000000050000000002000000000000000010200009800000000000000401000C0000000000000024000000500000000000088000000050000000000101000A00000000000000402001800000000000000801001400000000000000410003000000000000000300001800000000000200080000C00000000000400200000000000000200180800002800000000000100400006000000000000024000003000000000000E00000001800000000000920000000000000040001C40000003000000000000F
def M11 : Fin 82 → Fin 58 → ℚ := mat a11
theorem binary11 (i : Fin 82) (j : Fin 58) : M11 i j = 0 ∨ M11 i j = 1 := mat_binary a11 i j
private theorem tr11 : transTest 58 82 a11 t11 = true := by decide +kernel
theorem rows11 : ∀ i : Fin 82, ∃ j : Fin 58, M11 i j = 1 :=
  mat_rows (n:=58) (m:=82) (a:=a11) (by decide +kernel)
private theorem test11 : stepTest 1 34 58 82 a10 t11 = true := by decide +kernel
theorem step11 (i j : Fin 58) : (∑ w, M11 w i * M11 w j) =
    (∑ v, M10 i v * M10 j v) + if i=j then (1:ℚ) else 0 :=
  mat_step tr11 test11 i j

end Differential.MarkedR
