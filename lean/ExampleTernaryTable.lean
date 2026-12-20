import BlocksEdges
import Mathlib.Data.ZMod.Basic

/-!
# The parameter-twelve ternary example, local data

Slots 1 through 11 are offsets of ordinary edges. Offset 0 and the
separate tip are the two private lines. The local row and pair counts
below are checked directly on these thirteen slots.
-/
namespace TorsionRealization.TwelveTernary
open Finset Graph

abbrev Point := ZMod 12
abbrev Slot := Option Point
abbrev Row := Fin 45
abbrev Vertex := Line Point

/-- Local blocks, followed by seven singleton rows for each private slot. -/
def localRow (i : Row) : Finset Slot :=
  match i.val with
  | 0 => {some 1, some 7, none}
  | 1 => {some 1, some 11}
  | 2 => {some 2, some 6, none}
  | 3 => {some 2, some 7}
  | 4 => {some 2, some 9}
  | 5 => {some 2, some 11}
  | 6 => {some 3, some 6, some 0}
  | 7 => {some 3, some 7}
  | 8 => {some 3, some 9}
  | 9 => {some 3, some 11}
  | 10 => {some 4, some 6}
  | 11 => {some 4, some 7, some 0}
  | 12 => {some 4, some 9, none}
  | 13 => {some 4, some 11}
  | 14 => {some 5, some 7}
  | 15 => {some 5, some 11, some 0}
  | 16 => {some 8, some 6}
  | 17 => {some 8, some 7}
  | 18 => {some 8, some 9}
  | 19 => {some 8, some 11}
  | 20 => {some 10, some 6}
  | 21 => {some 10, some 7}
  | 22 => {some 10, some 9, some 0}
  | 23 => {some 10, some 11, none}
  | 24 => {some 6, some 7, some 11}
  | 25 => {some 1, some 2, some 8, some 0}
  | 26 => {some 3, some 5, some 8, none}
  | 27 => {some 4, some 5, some 10}
  | 28 => {some 1, some 3, some 4}
  | 29 => {some 1, some 5, some 6, some 9}
  | 30 => {some 0, none}
  | _ => if i.val % 2 = 1 then {some 0} else {none}

/-- The missing pairs, symmetrized. -/
def gaps (a : Point) : Finset Point :=
  match a.val with
  | 1 => {10}
  | 2 => {3,4,5,10}
  | 3 => {2,10}
  | 4 => {2,8}
  | 5 => {2}
  | 7 => {9}
  | 8 => {4,10}
  | 9 => {7,11}
  | 10 => {1,2,3,8}
  | 11 => {9}
  | _ => ∅

def gap : Slot → Slot → Bool
  | some a, some b => decide (b ∈ gaps a)
  | _, _ => false

def degree (i : Slot) := (univ.filter fun k => i ∈ localRow k).card

def together (i j : Slot) := (univ.filter fun k => i ∈ localRow k ∧ j ∈ localRow k).card

lemma nonempty : ∀ k, (localRow k).Nonempty := by decide

lemma total : (∑ k, (localRow k).card) = 93 := by decide

lemma loop_count : degree (some 0) = 13 := by decide
lemma tip_count : degree none = 13 := by decide

lemma edge_count : ∀ a : Point, a ≠ 0 →
    degree (some a) + degree (some (-a)) + (gaps a).card = 14 := by decide

lemma pair_count : ∀ i j, i ≠ j → together i j + (if gap i j then 1 else 0) = 1 := by
  decide

lemma gap_properties : ∀ a : Point, ∀ b ∈ gaps a, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    a ∈ gaps b ∧ b - a ∈ gaps (-a) := by decide

def coeff : Slot → ZMod 3
  | none => 0
  | some x => if x = 0 then 0 else if x ∈ ({1,2,3,4,5,8,10} : Finset Point) then 1 else -1

def sign (p : Point) : ZMod 3 := if p.val % 2 = 0 then 1 else -1

lemma coeff_nonzero : ∀ x, coeff (some x) ≠ 0 ↔ x ≠ 0 := by decide
lemma coeff_gap : ∀ x, ∀ y ∈ gaps x, coeff (some x) = coeff (some y) := by decide
lemma coeff_local : ∀ k, ∑ i ∈ localRow k, coeff i = 0 := by decide
lemma sign_succ : ∀ p, sign (p+1) = -sign p := by decide
lemma labels_match : ∀ p q, sign p * coeff (some (q-p)) = sign q * coeff (some (p-q)) := by
  decide

end TorsionRealization.TwelveTernary
