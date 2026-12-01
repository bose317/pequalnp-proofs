import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4218_aux

private def point (n : Nat) (i : Fin 7) : Bool := n.testBit i.val

private def bit (v : Bool) : ZMod 4 := if v then 1 else 0

set_option maxRecDepth 4096 in
private theorem separates (R : Finset (Fin 7 → Bool))
    (ha : point 1 ∈ R) (hb : point 4 ∈ R) (hc : point 5 ∈ R) (hz : point 0 ∉ R) :
    ¬ (@Finset.filter _ (fun x : Fin 7 → Bool =>
      ∃ c : (Fin 7 → Bool) → ZMod 4,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i))
      (fun _ => Classical.propDecidable _) Finset.univ = R) := by
  classical
  intro h
  apply hz
  rw [← h]
  refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
  let delta (a p : Fin 7 → Bool) : ZMod 4 := if p = a then 1 else 0
  refine ⟨fun p => delta (point 1) p + delta (point 4) p - delta (point 5) p, ?_, ?_⟩
  · simp [delta, Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hc]
  · intro i
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have collapse (a : Fin 7 → Bool) (mem : a ∈ R) :
        (∑ p ∈ R, delta a p * bit (p i)) = bit (a i) := by
      simp [delta, ite_mul, mem]
    rw [collapse _ ha, collapse _ hb, collapse _ hc]
    fin_cases i <;> decide

end PEqualNP.Outside.L_lib_4218_aux

theorem PEqualNP.Outside.L_lib_4218 : (¬ (
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 5, 6, 10, 11, 14, 17, 20, 21, 25, 26, 27, 29, 30, 33, 34, 36, 37, 38, 42, 43, 46, 49, 52, 53, 57, 58, 59, 61, 62, 65, 66, 68, 69, 70, 74, 75, 78, 81, 84, 85, 89, 90, 91, 93, 94, 97, 98, 100, 101, 102, 106, 107, 110, 113, 116, 117, 121, 122, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 4 rel = rel)) := by
  apply PEqualNP.Outside.L_lib_4218_aux.separates
  all_goals
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    decide +kernel
