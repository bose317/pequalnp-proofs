import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124947__k13

def bigNat_0 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def bigNat_1 : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000
def bigNat_2 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def bigNat_3 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000
def bigNat_4 : Nat := 0x700007000070000700007000070000700007000070000700007000070000700007000070000700000000000000000000000000000000000000000000000000000000000000000fffffffffffffff
def bigNat_5 : Nat := 0x3800038000380003800038000380003800038000380003800038000380003800038000380003800000000000000000000000000000000000000000000000000fffffffffffffff000000000000000
def bigNat_6 : Nat := 0x7c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0000000000000000000000000000000000000000000000fffff000000000000000000000000000000
def bigNat_7 : Nat := 0x80000800008000080000800008000080000800008000080000800008000080000800008000080000000000000000000000fffffffffffffffffffffffff00000000000000000000000000000000000
def bigNat_8 : Nat := 0x700007000070000700007000070000700007000070000700007000070000700007000070000700000000fffffffffffffff000000000000000000000000000000000000000000000000000000000000
def bigNat_9 : Nat := 0xf8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000f8000fffff000000000000000000000000000000000000000000000000000000000000000000000000000
def bigNat_10 : Nat := 0x8040080400804008040080400804008040080400804008040080400804008040080400804008040000000000000000fffff00000000000000000000fffff000000000000000fffff0000000000fffff
def bigNat_11 : Nat := 0x1100911009110091100911009110091100911009110091100911009110091100911009110091100900000000000000000000000000000000000fffff00000fffff000000000000000000000000000000
def bigNat_12 : Nat := 0x22092220922209222092220922209222092220922209222092220922209222092220922209222092000000000000000000000000000000fffff000000000000000000000000000000000000000000000
def bigNat_13 : Nat := 0x401004010040100401004010040100401004010040100401004010040100401004010040100401000000000000fffff0000000000fffff0000000000000000000000000fffff0000000000fffff00000
def bigNat_14 : Nat := 0x220002200022000220002200022000220002200022000220002200022000220002200022000220ffffffffff0000000000fffff0000000000000000000000000000000000000000fffff0000000000
def bigNat_15 : Nat := 0x84c0484c0484c0484c0484c0484c0484c0484c0484c0484c0484c0484c0484c0484c0484c0484c0400000000000000000000000000000000000000000000000000fffff0000000000000000000000000

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 320
def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1
def M2 : ℕ := bigNat_2
def NGOAL : ℕ := bigNat_3
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def rows2P : List (Fin 6 × Fin 6) := [
  (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
  (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,3),(0,3),(0,3),
  (0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),
  (0,3),(0,3),(0,3),(0,3),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),
  (0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),
  (1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),
  (1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,3),(1,3),(1,3),(1,3),
  (1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),
  (1,3),(1,3),(1,3),(1,3),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),
  (1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),
  (2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),
  (2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,0),(3,0),(3,0),(3,0),
  (3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),
  (3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),
  (3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),
  (3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),
  (3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,3),(3,3),(3,3),(3,3),
  (3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),
  (3,3),(3,3),(3,3),(3,3),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),
  (3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),(3,4),
  (4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),
  (4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,3),(4,3),(4,3),(4,3),
  (4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),
  (4,3),(4,3),(4,3),(4,3),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),
  (4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),(4,4),
  (5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),
  (5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(0,1),(0,2),(0,5),(1,1),
  (1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),
  (5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),
  (2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),
  (0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),
  (4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),
  (1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),
  (5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),
  (2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),
  (0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),
  (4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),
  (1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),
  (5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),
  (2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),
  (0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),
  (4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),
  (1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),
  (5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),
  (2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),
  (0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),
  (4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),
  (1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),
  (5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),
  (2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),
  (0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),
  (4,1),(4,2),(4,5),(5,0),(5,1),(5,2),(5,3),(5,5),(0,1),(0,2),(0,5),(1,1),
  (1,2),(1,4),(2,0),(2,2),(2,3),(2,4),(2,5),(3,5),(4,1),(4,2),(4,5),(5,0),
  (5,1),(5,2),(5,3),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X2P : List (List Bool) := rows2P.map oneRow

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

def INP2P : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15]
def rootAt (budget : ℕ) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (budget + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (budget + 1)) l) M60 &&
    (if NT && Nat.beq l.length budget then disjPair l else true)
def rootStocks (budget : ℕ) : List (List ℕ) := INP2P.sublists.filter (rootAt budget)
def okRoot := rootAt 13
def ROOTS := rootStocks 13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP2P_cov : (List.range 12).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hGOAL_eq : enc (rows2P.map (fun p => (17607436889 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

abbrev Dead (x : ℕ) := x = 0 ∨ x = M2

def charge (x : ℕ) : ℕ := if Dead x then 1 else 0

def lost (f : ℕ → ℕ) (s : Finset ℕ) : ℕ := (s.filter (fun a => Dead (f a))).card

def pool (f : ℕ → ℕ) (s : Finset ℕ) : Finset ℕ := (s.image f).filter (fun a => ¬ Dead a)

theorem lost_le (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) :
    lost f (insert a s) ≤ lost f s + charge (f a) := by
  by_cases h : Dead (f a)
  · simpa [lost, charge, Finset.filter_insert, h] using
      Finset.card_insert_le a (s.filter (fun i => Dead (f i)))
  · simp [lost, charge, Finset.filter_insert, h]

theorem lost_eq (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    lost f (insert a s) = lost f s + charge (f a) := by
  have hn : a ∉ s.filter (fun i => Dead (f i)) := fun h => ha (Finset.mem_filter.mp h).1
  by_cases h : Dead (f a) <;> simp [lost, charge, Finset.filter_insert, h, hn]

theorem pool_mem {f : ℕ → ℕ} {a : ℕ} {s : Finset ℕ} (ha : a ∈ s) (hd : ¬ Dead (f a)) :
    f a ∈ pool f s := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f ha, hd⟩

theorem pool_sub {f : ℕ → ℕ} {r : Finset ℕ} {v : ℕ} {av : Finset ℕ}
    (hr : pool f r ⊆ av) (hv : Dead (f v) ∨ f v ∈ av) : pool f (insert v r) ⊆ av := by
  intro x hx
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hv.resolve_left hd
  · exact hr (pool_mem ha hd)

theorem pool_mono {f : ℕ → ℕ} {r s : Finset ℕ} (h : r ⊆ s) : pool f r ⊆ pool f s :=
  Finset.filter_subset_filter _ (Finset.image_subset_image h)

theorem build_sub {k : ℕ} {r s : Finset ℕ} (h : r ⊆ s)
    (hb : build bopP uopP M60 k r) : build bopP uopP M60 k s := by
  induction k generalizing r s with
  | zero => exact h hb
  | succ k ih =>
    rcases hb with skip | ⟨a, ha, b, hb, hne, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih h skip)
    · exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hne, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)
    · exact Or.inr (Or.inr ⟨a, h ha, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)

structure Restriction (f : ℕ → ℕ) : Prop where
  goal : f M60 = M60
  maskAnd : ∀ a, f a &&& M2 = f a
  maskOr : ∀ a, f a ||| M2 = M2
  mapAnd : ∀ a b, f (a &&& b) = f a &&& f b
  mapOr : ∀ a b, f (a ||| b) = f a ||| f b
  mapNot : ∀ a, f (M2 ^^^ a) = M2 ^^^ f a

theorem bin_restrict {f : ℕ → ℕ} (hf : Restriction f) {a b z : ℕ} (hz : z ∈ bopP a b) :
    ((Dead (f z) ∨ f z = f a ∨ f z = f b) ∧ charge (f a) + charge (f b) ≤ charge (f z) + 1) ∨
    (¬ Dead (f a) ∧ ¬ Dead (f b) ∧ f a ≠ f b ∧ f z ∈ bopP (f a) (f b)) := by
  have hop : f z = f a &&& f b ∨ f z = f a ||| f b := by
    have h := (Finset.mem_filter.mp hz).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inl (hf.mapAnd a b)
    · exact Or.inr (hf.mapOr a b)
  have sa (ha : Dead (f a)) : Dead (f z) ∨ f z = f b := by
    rcases ha with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, Nat.and_comm M2, Nat.or_comm M2, hf.maskAnd, hf.maskOr]
  have sb (hb : Dead (f b)) : Dead (f z) ∨ f z = f a := by
    rcases hb with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, hf.maskAnd, hf.maskOr]
  by_cases ha : Dead (f a)
  · rcases sa ha with hd | he
    · exact Or.inl ⟨Or.inl hd, by by_cases hb : Dead (f b) <;> simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inr he), by simp [he, charge, ha, Nat.add_comm]⟩
  by_cases hb : Dead (f b)
  · rcases sb hb with hd | he
    · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inl he), by simp [he, charge, ha, hb]⟩
  by_cases hd : Dead (f z)
  · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb]⟩
  by_cases he : f a = f b
  · have hz' : f z = f b := by simpa [he] using hop
    exact Or.inl ⟨Or.inr (Or.inr hz'), by simp [charge, ha, hb]⟩
  · exact Or.inr ⟨ha, hb, he, Finset.mem_filter.mpr ⟨by simpa using hop, not_or.mp hd⟩⟩

theorem restrict_live {f : ℕ → ℕ} (hf : Restriction f) {k : ℕ} {s : Finset ℕ}
    (h : live bopP uopP M60 k s) :
    ∃ j, j + lost f s ≤ k ∧ build bopP uopP M60 j (pool f s) := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at h
    subst s
    have hd : ¬ Dead M60 := not_or.mpr hM60_proper
    refine ⟨0, by simp [lost, hf.goal, hM60_proper.1, hM60_proper.2], ?_⟩
    change M60 ∈ pool f {M60}
    have hd' : ¬ Dead (f M60) := by rw [hf.goal]; exact hd
    simpa only [hf.goal] using pool_mem (Finset.mem_singleton_self M60) hd'
  | succ k ih =>
    rcases h with h | ⟨a, _, b, _, _, z, hz, fresh, r, rfl, tail⟩ |
      ⟨a, _, z, hz, fresh, r, rfl, tail⟩
    · obtain ⟨j, hj, hb⟩ := ih h
      exact ⟨j, by omega, hb⟩
    · obtain ⟨j, hj, ht⟩ := ih tail
      let s := insert a (insert b r)
      have ha : a ∈ s := by simp [s]
      have hb : b ∈ s := by simp [s]
      have hr : r ⊆ s := fun w hw => by simp [s, hw]
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a (insert b r)
      have hcb := lost_le f b r
      rcases bin_restrict hf hz with ⟨simple, hc⟩ | ⟨da, db, ne, hz'⟩
      · have hv : Dead (f z) ∨ f z ∈ pool f s := by
          by_cases d : Dead (f z)
          · exact Or.inl d
          · rcases simple.resolve_left d with e | e
            · exact Or.inr (e ▸ pool_mem ha (e ▸ d))
            · exact Or.inr (e ▸ pool_mem hb (e ▸ d))
        exact ⟨j, by omega, build_sub (pool_sub hr' hv) ht⟩
      · have hv : pool f (insert z r) ⊆ insert (f z) (pool f s) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inl ⟨f a, pool_mem ha da, f b, pool_mem hb db, ne,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, db, ite_false, Nat.add_zero] at hca hcb
        omega
    · obtain ⟨j, hj, ht⟩ := ih tail
      have hr : r ⊆ insert a r := Finset.subset_insert _ _
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a r
      have hn : f z = M2 ^^^ f a := by
        have hmem : z ∈ ({M2 ^^^ a} : Finset ℕ).filter (fun x => x ≠ 0 ∧ x ≠ M2) := hz
        have he : z = M2 ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).1
        rw [he, hf.mapNot]
      by_cases dz : Dead (f z)
      · exact ⟨j, by by_cases da : Dead (f a) <;> simp [charge, da] at hca <;> omega,
          build_sub (pool_sub hr' (Or.inl dz)) ht⟩
      · have da : ¬ Dead (f a) := by
          rintro (e | e) <;> apply dz <;> simp [Dead, hn, e]
        have hz' : f z ∈ uopP (f a) := by
          simp only [uopP, NT, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨hn, not_or.mp dz⟩
        have hv : pool f (insert z r) ⊆ insert (f z) (pool f (insert a r)) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inr ⟨f a, pool_mem (Finset.mem_insert_self _ _) da,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, ite_false, Nat.add_zero] at hca
        omega

def project (keep p q x : ℕ) : ℕ :=
  ((x &&& keep) &&& M2) ||| ((M2 ^^^ keep) &&&
    ((if x.testBit p then M60 else 0) ||| (if x.testBit q then NGOAL else 0)))

def pick (keep p q i : ℕ) := if keep.testBit i then i else if i < P then p else q

theorem project_bit (keep p q x i : ℕ) : (project keep p q x).testBit i =
    (decide (i < 2 * P) && x.testBit (pick keep p q i)) := by
  unfold project pick
  rw [← hNGOAL_def]
  by_cases hi : i < P <;> by_cases hj : i < 2 * P <;>
    cases h₀ : keep.testBit i <;> cases h₁ : x.testBit p <;> cases h₂ : x.testBit q <;>
    simp [hi, hj, h₀, h₁, h₂, testBit_M2, testBit_M60] <;> omega

theorem project_hom {keep p q : ℕ} (hp : p < P) (hq : P ≤ q) (hq' : q < 2 * P) :
    Restriction (project keep p q) := by
  have hi {x i : ℕ} (h : 2 * P ≤ i) : (project keep p q x).testBit i = false := by
    simp [project_bit, Nat.not_lt_of_ge h]
  refine ⟨?_, fun _ => land_M2 (fun _ => hi), fun _ => lor_M2 (fun _ => hi), ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [project_bit, testBit_M60, testBit_M60]
    by_cases h : i < P <;> cases e : keep.testBit i <;> simp [pick, h, e, hp, Nat.not_lt_of_ge hq] <;> omega
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_land]
    cases decide (i < 2 * P) <;> simp
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_lor]
    cases decide (i < 2 * P) <;> simp
  · intro a; apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 2 * P
    · have h' : pick keep p q i < 2 * P := by unfold pick; split_ifs <;> omega
      simp [project_bit, testBit_M2, h, h']
    · simp [project_bit, testBit_M2, h]

def viable (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (k + 1) &&
    (if Nat.beq ws.length (k + 1) then Nat.beq (ncuts false ws) M60 else
     if Nat.beq ws.length k then disjPair ws else Nat.beq (ncuts true ws) M60)

theorem live_viable {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) : viable k ws = true := by
  have hc := live_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  refine Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hc, ?_⟩
  split_ifs with h1 h2
  · exact Nat.beq_eq.mpr (ncuts0_of_live hn h (Or.inr (Nat.beq_eq.mp h1)))
  · exact disjPair_of_live hn h (Nat.beq_eq.mp h2)
  · exact Nat.beq_eq.mpr (ncuts1_of_live h)

def excludes (k : ℕ) (av : List ℕ) : Bool :=
  av.sublists.all (fun l => !viable k l || !nopt k l)

theorem excludes_sound {k : ℕ} {av : List ℕ} (hn : av.Nodup) (he : excludes k av = true)
    (hb : build bopP uopP M60 k av.toFinset) : False := by
  obtain ⟨S, hS, h⟩ := compress hb
  let l := av.filter (fun x => decide (x ∈ S))
  have hl : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have h' : live bopP uopP M60 k l.toFinset := hl ▸ h
  have nd : l.Nodup := hn.filter _
  have chk := List.all_eq_true.mp he l (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable nd h', nopt_complete k l nd h'] at chk

def survivors (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.map f).filter (fun x => decide (¬ Dead x))

theorem survivors_pool (f : ℕ → ℕ) (l : List ℕ) :
    (survivors f l).toFinset = pool f l.toFinset := by
  ext x; simp [survivors, pool]

end CircP
end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped Classical
section Counted
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def countedBuild : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, n, av => countedBuild k n av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, countedBuild k n (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, 0 < n ∧ countedBuild k (n - 1) (insert z av))

def countedLive : ℕ → ℕ → Finset α → Prop
  | 0, _, s => s = {goal}
  | k + 1, n, s => countedLive k n s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ countedLive k n (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧ 0 < n ∧
        ∃ rest : Finset α, s = insert a rest ∧ countedLive k (n - 1) (insert z rest))

variable {bop uop goal}
theorem countedLive_weaken {k u v : ℕ} {s : Finset α} (h : countedLive bop uop goal k u s)
    (le : u ≤ v) : countedLive bop uop goal k v s := by
  induction k generalizing u v s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hn, z, hz, hf, r, hr, tail⟩ | ⟨a, ha, z, hz, hf, hu, r, hr, tail⟩
    · exact Or.inl (ih skip le)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hn,z,hz,hf,r,hr,ih tail le⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,hf,by omega,r,hr,ih tail (by omega)⟩)
theorem counted_compress {k u : ℕ} {av : Finset α} (h : countedBuild bop uop goal k u av) :
    ∃ s ⊆ av, countedLive bop uop goal k u s := by
  induction k generalizing av u with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, hu, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl (countedLive_weaken hrun (by omega))⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), hu, rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

end Counted
theorem counted_gate_step {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a ∧ g.op = GateOp.not)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩, rfl⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩, rfl⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

theorem to_countedBuild (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      ∀ u, (gs.filter (fun (g : Gate) => decide (g.op = GateOp.not))).length ≤ u → countedBuild bopP uopP M60 gs.length u av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho u hu
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho u hu
    obtain ⟨z, hz, hbz⟩  := counted_gate_step hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    have htail : (gs.filter (fun (g : Gate) => decide (g.op = GateOp.not))).length ≤ u := by
      apply Nat.le_trans _ hu
      by_cases hg : g.op = GateOp.not <;> simp [List.filter_cons, hg]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz, hnot⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho u htail)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho u htail⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have hs : (gs.filter (fun (g : Gate) => decide (g.op = GateOp.not))).length + 1 ≤ u := by simpa [List.filter_cons, hnot] using hu
      exact Or.inr (Or.inr ⟨a, ha, z, hz, by omega,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho (u - 1) (by omega)⟩)

end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13
def sepAt (w i j : ℕ) : Prop := w.testBit i = true ∧ w.testBit j = false

def forcedAt (s : Finset ℕ) (x i j : ℕ) : Prop :=
  x ∈ s ∧ sepAt x i j ∧ ∀ w ∈ s, sepAt w i j → w = x

lemma sepAt_bop (i j a b z : ℕ) (hz : z ∈ bopP a b) (hd : sepAt z i j) :
    sepAt a i j ∨ sepAt b i j := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [sepAt, Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit i <;> cases a.testBit j <;> cases b.testBit i <;> cases b.testBit j <;> simp

def afterMerge (a b z x : ℕ) : ℕ := if x = a ∨ x = b then z else x

lemma transferForced {r : Finset ℕ} {k a b z x i j : ℕ} (ha : a ∉ r) (hb : b ∉ r)
    (hz : z ∈ bopP a b) (tail : live bopP uopP M60 k (insert z r))
    (ht : (insert z r).card = k+1) (hg : sepAt M60 i j) (f : forcedAt (insert a (insert b r)) x i j) :
    forcedAt (insert z r) (afterMerge a b z x) i j := by
  have uniq (w : ℕ) (hm : w ∈ insert z r) (hd : sepAt w i j) : w = afterMerge a b z x := by
    rcases Finset.mem_insert.mp hm with rfl | hr
    · rcases sepAt_bop i j a b w hz hd with h1 | h2
      · have eq := f.2.2 a (by simp) h1; simp [afterMerge, ← eq]
      · have eq := f.2.2 b (by simp) h2; simp [afterMerge, ← eq]
    · have eq := f.2.2 w (by simp [hr]) hd
      subst x
      have h1 : w ≠ a := fun e => ha (e ▸ hr)
      have h2 : w ≠ b := fun e => hb (e ▸ hr)
      simp [afterMerge, h1, h2]
  obtain ⟨w, hw, hd⟩ := live_tight (fun u => sepAt u i j) hg (sepAt_bop i j) tail ht
  have e := uniq w hw hd
  exact ⟨e ▸ hw, e ▸ hd, uniq⟩

lemma clashLast {s : Finset ℕ} {x y z p n nx px ny py : ℕ} (hne : x ≠ y)
    (fx : forcedAt s x p nx) (fx' : forcedAt s x px n)
    (fy : forcedAt s y p ny) (fy' : forcedAt s y py n)
    (zx : sepAt z p nx) (zx' : sepAt z px n)
    (op : z = x &&& y ∨ z = x ||| y) : False := by
  have hy1 : y.testBit nx = true := by
    cases e : y.testBit nx
    · exact False.elim (hne (fx.2.2 y fy.1 ⟨fy.2.1.1,e⟩).symm)
    · rfl
  have hy2 : y.testBit px = false := by
    cases e : y.testBit px
    · rfl
    · exact False.elim (hne (fx'.2.2 y fy.1 ⟨e,fy'.2.1.2⟩).symm)
  rcases op with rfl | rfl
  · have h := zx'.1; simp [hy2] at h
  · have h := zx.2; simp [hy1] at h

lemma tightNoClash {k : ℕ} {s : Finset ℕ} (h : live bopP uopP M60 k s) (hc : s.card = k+1)
    {x y p n nx px ny py : ℕ} (hne : x ≠ y)
    (f1 : forcedAt s x p nx) (f2 : forcedAt s x px n)
    (f3 : forcedAt s y p ny) (f4 : forcedAt s y py n)
    (g1 : sepAt M60 p nx) (g2 : sepAt M60 px n)
    (g3 : sepAt M60 p ny) (g4 : sepAt M60 py n) : False := by
  induction k generalizing s x y with
  | zero =>
    change s = {M60} at h; subst s
    exact hne ((Finset.mem_singleton.mp f1.1).trans (Finset.mem_singleton.mp f3.1).symm)
  | succ k ih =>
    rcases h with skip | ⟨a,_,b,_,hab,z,hz,hout,r,rfl,tail⟩ | ⟨a,_,z,_,hout,r,rfl,tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ r := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have hin1 := Finset.card_insert_le a (insert b r); have hin2 := Finset.card_insert_le b r
      have he : (insert z r).card = k+1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have ha : a ∉ r := by
        intro hm; rw [Finset.insert_comm, Finset.insert_eq_of_mem hm] at hc; omega
      have hb : b ∉ r := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc
        have := Finset.card_insert_le a r; omega
      have t1 := transferForced ha hb hz tail he g1 f1
      have t2 := transferForced ha hb hz tail he g2 f2
      have t3 := transferForced ha hb hz tail he g3 f3
      have t4 := transferForced ha hb hz tail he g4 f4
      by_cases eq : afterMerge a b z x = afterMerge a b z y
      · have hxz : x ≠ z := fun e => hout (e ▸ f1.1)
        have hyz : y ≠ z := fun e => hout (e ▸ f3.1)
        have swap : x = a ∧ y = b ∨ x = b ∧ y = a := by
          unfold afterMerge at eq; split_ifs at eq with xx yy yy <;> grind
        have op : z = a &&& b ∨ z = a ||| b := by
          simpa [bopP] using (Finset.mem_filter.mp hz).1
        rcases swap with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact clashLast hne f1 f2 f3 f4 (by simpa [afterMerge] using t1.2.1)
            (by simpa [afterMerge] using t2.2.1) op
        · exact clashLast hne f1 f2 f3 f4 (by simpa [afterMerge] using t1.2.1)
            (by simpa [afterMerge] using t2.2.1) (by simpa [Nat.land_comm, Nat.lor_comm] using op)
      · exact ih tail he eq t1 t2 t3 t4
    · have hzr : z ∉ r := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have := Finset.card_insert_le a r; omega
structure ClashHint where
  x : ℕ
  y : ℕ
  p : ℕ
  n : ℕ
  nx : ℕ
  px : ℕ
  ny : ℕ
  py : ℕ

def sepBool (w p n : ℕ) : Bool := w.testBit p && !w.testBit n

def forcedBool (ws : List ℕ) (x p n : ℕ) : Bool :=
  ws.contains x && sepBool x p n && ws.all (fun w => !sepBool w p n || w == x)

lemma forcedBool_sound (ws : List ℕ) (x p n : ℕ) (h : forcedBool ws x p n = true) :
    forcedAt ws.toFinset x p n := by
  simp only [forcedBool, Bool.and_eq_true, List.contains_iff_mem] at h
  refine ⟨List.mem_toFinset.mpr h.1.1, by simpa [sepBool,sepAt] using h.1.2, ?_⟩
  intro w hw d
  have hsep : sepBool w p n = true := by simpa [sepBool,sepAt] using d
  have := List.all_eq_true.mp h.2 w (List.mem_toFinset.mp hw)
  simpa [hsep] using this

def ClashHint.ok (h : ClashHint) (ws : List ℕ) : Bool :=
  h.x != h.y && forcedBool ws h.x h.p h.nx && forcedBool ws h.x h.px h.n &&
    forcedBool ws h.y h.p h.ny && forcedBool ws h.y h.py h.n &&
    sepBool M60 h.p h.nx && sepBool M60 h.px h.n &&
    sepBool M60 h.p h.ny && sepBool M60 h.py h.n

lemma ClashHint.reject {ws : List ℕ} {k : ℕ} (f : ClashHint) (ok : f.ok ws = true) (hn : ws.Nodup)
    (hl : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k+1) : False := by
  simp only [ClashHint.ok, Bool.and_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne,h1⟩,h2⟩,h3⟩,h4⟩,g1⟩,g2⟩,g3⟩,g4⟩ := ok
  apply tightNoClash hl ((List.toFinset_card_of_nodup hn).trans hc) hne
    (forcedBool_sound _ _ _ _ h1) (forcedBool_sound _ _ _ _ h2)
    (forcedBool_sound _ _ _ _ h3) (forcedBool_sound _ _ _ _ h4)
  · simpa [sepBool, sepAt] using g1
  · simpa [sepBool, sepAt] using g2
  · simpa [sepBool, sepAt] using g3
  · simpa [sepBool, sepAt] using g4

structure CutEntry where
  wire : ℕ
  cuts : ℕ
  positiveRows : ℕ
  negativeColumns : ℕ

def pickLow (z : ℕ) : ℕ := (z &&& (z ^^^ (z-1))).log2

def allPositiveRows : ℕ := 0x1000010000100001000010000100001000010000100001000010000100001000010000100001

def multiCuts : List ℕ → ℕ → ℕ → ℕ
  | [], _, twice => twice
  | x::xs, seen, twice =>
    let c := nsep0 x
    multiCuts xs (seen ||| c) (twice ||| (seen &&& c))

def rowHigh : ℕ := allPositiveRows <<< 19

def rowLow : ℕ := M60 ^^^ rowHigh

def columnMask (w : ℕ) : ℕ :=
  let a := w ||| (w >>> 160)
  let b := a ||| (a >>> 80)
  let c := b ||| (b >>> 40)
  (c ||| (c >>> 20)) &&& 1048575

def entriesFast : List ℕ → ℕ → List CutEntry
  | [], _ => []
  | x::xs, alone =>
    let unique := nsep0 x &&& alone
    let tail := entriesFast xs alone
    if unique == 0 then tail else
    let rr := ((((unique &&& rowLow) + rowLow) ||| unique) &&& rowHigh)
    ⟨x,unique,rr,columnMask unique⟩ :: tail

def pairHint (x y : CutEntry) : Option ClashHint :=
  let pp := x.positiveRows &&& y.positiveRows
  let nn := x.negativeColumns &&& y.negativeColumns
  if pp == 0 || nn == 0 then none else
  let p := 20 * (pickLow pp / 20)
  let n := pickLow nn
  let col := allPositiveRows <<< n
  let nx := P + pickLow ((x.cuts >>> p) &&& 1048575)
  let px := 20 * (pickLow (x.cuts &&& col) / 20)
  let ny := P + pickLow ((y.cuts >>> p) &&& 1048575)
  let py := 20 * (pickLow (y.cuts &&& col) / 20)
  some ⟨x.wire,y.wire,p,P+n,nx,px,ny,py⟩

def hintSearch : List CutEntry → Option ClashHint
  | [] => none
  | x::xs => match xs.findSome? (pairHint x) with
      | none => hintSearch xs
      | some h => some h

def canReadOnce (k : ℕ) (ws : List ℕ) : Bool :=
  if ws.length != k+1 then true else
  match hintSearch (entriesFast ws (M60 ^^^ multiCuts ws 0 0)) with
  | none => true
  | some h => !h.ok ws

theorem canReadOnce_sound {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 k ws.toFinset) :
    canReadOnce k ws = true := by
  unfold canReadOnce; split <;> rename_i hcond
  · rfl
  · have hc : ws.length = k+1 := by simpa using hcond
    split <;> rename_i he
    · rfl
    · rename_i f; cases eq : f.ok ws
      · rfl
      · exact False.elim (f.reject eq hn h hc)

def smart1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) reach1
    (fun k ih ws => stepF (k+1) (fun c => canReadOnce (k+1) c && ih c) ws)

def smart : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k+1, ws => smart1 k ws

theorem smart_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    smart k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; exact nopt_complete 0 ws hn h
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k+1) (fun c => canReadOnce (k+1) c && smart (k+1) c) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c,hc,hnc,hlc⟩ := step_kidsL hn h hg
        exact ⟨c,hc, by simp [canReadOnce_sound hnc hlc, ih c hnc hlc]⟩
end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13

section CountedFacts
variable {α : Type} [DecidableEq α] {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
theorem eraseCount {k u : ℕ} {s : Finset α} (h : countedLive bop uop goal k u s) :
    live bop uop goal k s := by
  induction k generalizing u s with
  | zero => exact h
  | succ k ih =>
    rcases h with a | ⟨a,ha,b,hb,n,z,hz,hf,r,hr,t⟩ | ⟨a,ha,z,hz,hf,_,r,hr,t⟩
    · exact Or.inl (ih a)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,n,z,hz,hf,r,hr,ih t⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,hf,r,hr,ih t⟩)
theorem zeroCount {k : ℕ} {s : Finset α} (h : countedLive bop uop goal k 0 s) :
    live bop (fun _ => ∅) goal k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with a | ⟨a,ha,b,hb,n,z,hz,hf,r,hr,t⟩ | ⟨_,_,_,_,_,no,_⟩
    · exact Or.inl (ih a)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,n,z,hz,hf,r,hr,ih t⟩)
    · omega
theorem first_counted {k u : ℕ} {s : Finset α} (h : countedLive bop uop goal (k + 1) u s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ countedLive bop uop goal k u (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧ 0 < u ∧
      ∃ rest : Finset α, s = insert a rest ∧ countedLive bop uop goal k (u-1) (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, hu, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, hu, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

end CountedFacts
lemma ncuts0_counted {k : ℕ} {ws : List ℕ}     (h : countedLive bopP uopP M60 k 0 ws.toFinset) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp at hz) (zeroCount h)
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem countedStep {k u : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : countedLive bopP uopP M60 (k + 2) u ws.toFinset) (hng : ws ≠ [M60]) :
    (∃ c ∈ outerKids (u != 0) (k+2) ws.length ws ws [] 0,
      c.Nodup ∧ countedLive bopP uopP M60 (k+1) u c.toFinset) ∨
    (0 < u ∧ ∃ c ∈ uKids true (k+2) ws.length ws ws [] 0,
      c.Nodup ∧ countedLive bopP uopP M60 (k+1) (u-1) c.toFinset) := by
  rcases first_counted h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, hu, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card (eraseCount h); rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card (eraseCount tail)
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ countedLive bopP uopP M60 (k+1) u c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ eraseCount tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hfc ▸ tail⟩
    left
    have sep : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts (u != 0) c = M60 := by
      intro c hn hfc
      by_cases hu : u = 0
      · subst u
        exact ncuts0_counted (hfc ▸ tail)
      · rw [show (u != 0) = true from bne_iff_ne.mpr hu]
        exact ncuts1_of_live (hfc ▸ eraseCount tail)
    obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    · exact go hws hs hz sep
    · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) sep
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card (eraseCount tail)
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ eraseCount tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    exact Or.inr ⟨hu,c,hmem_un,hnc,hfc ▸ tail⟩
end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13
namespace ChainPrune

theorem zeroSep {q i j : ℕ} {s : Finset ℕ} (h : countedLive bopP uopP M60 q 0 s)
    (goal : sepAt M60 i j) : ∃ w ∈ s, sepAt w i j := by
  induction q generalizing s with
  | zero => change s = {M60} at h; exact ⟨M60, by simp [h], goal⟩
  | succ q ih =>
    rcases h with skip | ⟨x,hx,y,hy,_,z,hz,_,r,rfl,tail⟩ | ⟨_,_,_,_,_,hu,_⟩
    · exact ih skip
    · obtain ⟨w,hm,hs⟩ := ih tail
      rcases Finset.mem_insert.mp hm with rfl | hr
      · rcases sepAt_bop i j x y w hz hs with h1 | h2
        · exact ⟨x,hx,h1⟩
        · exact ⟨y,hy,h2⟩
      · exact ⟨w,by simp [hr],hs⟩
    · omega

def NoSep (s : Finset ℕ) (i j : ℕ) : Prop := ∀ w ∈ s, ¬sepAt w i j

lemma afterBin {x y z i j : ℕ} {r : Finset ℕ} (h : NoSep (insert x (insert y r)) i j)
    (hz : z ∈ bopP x y) : NoSep (insert z r) i j := by
  intro w hw hs
  rcases Finset.mem_insert.mp hw with rfl | hr
  · rcases sepAt_bop i j x y w hz hs with h1 | h2
    · exact h x (by simp) h1
    · exact h y (by simp) h2
  · exact h w (by simp [hr]) hs

theorem fourChain {q a b c d : ℕ} {s : Finset ℕ}
    (run : countedLive bopP uopP M60 q 1 s)
    (ab : NoSep s a b) (bc : NoSep s b c) (cd : NoSep s c d)
    (vab : sepAt M60 a b) (vcd : sepAt M60 c d)
    (mb : M2.testBit b = true) (mc : M2.testBit c = true) : False := by
  induction q generalizing s with
  | zero => change s = {M60} at run; exact ab M60 (by simp [run]) vab
  | succ q ih =>
    rcases run with skip | ⟨x,_,y,_,_,z,hz,_,r,rfl,tail⟩ | ⟨x,hx,z,hz,_,_,r,rfl,tail⟩
    · exact ih skip ab bc cd
    · exact ih tail (afterBin ab hz) (afterBin bc hz) (afterBin cd hz)
    · have need (i j : ℕ) (v : sepAt M60 i j) (n : NoSep (insert x r) i j) : sepAt z i j := by
        obtain ⟨w,hw,hs⟩ := zeroSep tail v
        rcases Finset.mem_insert.mp hw with rfl | hr
        · exact hs
        · exact (n w (by simp [hr]) hs).elim
      have z0 := (need a b vab ab).2
      have z1 := (need c d vcd cd).1
      have ez : z = M2 ^^^ x := by simpa [uopP,NT] using (Finset.mem_filter.mp (show z ∈ ({M2 ^^^ x} : Finset ℕ).filter _ from hz)).1
      rw [ez,Nat.testBit_xor,mb] at z0
      rw [ez,Nat.testBit_xor,mc] at z1
      exact bc x hx ⟨by simpa using z0, by simpa using z1⟩

structure Hint where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def noSepB (ws : List ℕ) (i j : ℕ) : Bool := ws.all (fun w => !sepBool w i j)

lemma noSepB_sound {ws : List ℕ} {i j : ℕ} (h : noSepB ws i j = true) : NoSep ws.toFinset i j := by
  intro w hw hs
  have e := List.all_eq_true.mp h w (List.mem_toFinset.mp hw)
  have ok : sepBool w i j = true := by simpa [sepBool,sepAt] using hs
  simp [ok] at e

def Hint.valid (h : Hint) (ws : List ℕ) : Bool :=
  noSepB ws h.a h.b && noSepB ws h.b h.c && noSepB ws h.c h.d &&
  sepBool M60 h.a h.b && sepBool M60 h.c h.d && M2.testBit h.b && M2.testBit h.c

lemma Hint.excludes {ws : List ℕ} {h : Hint} {q : ℕ} (ok : h.valid ws = true)
    (run : countedLive bopP uopP M60 q 1 ws.toFinset) : False := by
  simp only [Hint.valid, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ab,bc⟩,cd⟩,vab⟩,vcd⟩,mb⟩,mc⟩ := ok
  exact fourChain run (noSepB_sound ab) (noSepB_sound bc) (noSepB_sound cd)
    (by simpa [sepBool,sepAt] using vab) (by simpa [sepBool,sepAt] using vcd) mb mc

def reverseCuts : List ℕ → ℕ
  | [] => 0
  | w :: ws => nsepA w ||| reverseCuts ws

def propose (ws : List ℕ) (missing : ℕ) : Option Hint :=
  let ending := columnMask missing
  let starting := (((missing &&& rowLow) + rowLow) ||| missing) &&& rowHigh
  let selector := (((starting >>> 19) * 1048575) &&& (allPositiveRows * ending))
  let eligible := selector &&& (M60 ^^^ reverseCuts ws)
  if eligible == 0 then none else
  let j := pickLow eligible
  let c := 20 * (j / 20)
  let b := j % 20
  let a := 20 * (pickLow (missing &&& (allPositiveRows <<< b)) / 20)
  let d := pickLow ((missing >>> c) &&& 1048575)
  some ⟨a,P+b,c,P+d⟩

def allows (ws : List ℕ) : Bool :=
  let missing := M60 ^^^ ncuts false ws
  if missing == 0 then true else
  match propose ws missing with
  | none => true
  | some h => !h.valid ws

theorem allows_sound {ws : List ℕ} {q : ℕ} (h : countedLive bopP uopP M60 q 1 ws.toFinset) :
    allows ws = true := by
  dsimp only [allows]; split
  · rfl
  · split
    · rfl
    · rename_i hint he; cases hv : hint.valid ws
      · rfl
      · exact False.elim (hint.excludes hv h)

end ChainPrune
end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13
def wIndex : List (ℕ × ℕ) → ℕ → ℕ
  | [], j => if j < P then 0 else P
  | (i,m)::bs, j => if m.testBit j then i else wIndex bs j

def wShuffle : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => project 0 0 P x
  | (i,m)::bs,x => ((if x.testBit i then m else 0) &&& M2) ||| ((M2 ^^^ m) &&& wShuffle bs x)

theorem wShuffle_bit (bs : List (ℕ × ℕ)) (x j : ℕ) :
    (wShuffle bs x).testBit j = (decide (j < 2*P) && x.testBit (wIndex bs j)) := by
  induction bs with
  | nil =>
    simp [wShuffle,wIndex,project_bit,pick]
  | cons a tl ih =>
    obtain ⟨i,m⟩ := a
    simp only [wShuffle,wIndex,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor,ih,testBit_M2]
    by_cases hj : j < 2 * P <;> cases hm : m.testBit j <;> cases hi : x.testBit i <;> simp [hj,hm,hi]

def wValid (bs : List (ℕ × ℕ)) : Bool :=
  (List.range (2*P)).all fun j =>
    decide (wIndex bs j < 2*P) && (decide (wIndex bs j < P) == decide (j < P))

theorem wShuffle_hom {bs} (v : wValid bs = true) : Restriction (wShuffle bs) := by
  have hh (j) (hj : j < 2*P) : wIndex bs j < 2*P ∧ (wIndex bs j < P ↔ j < P) := by
    have h := List.all_eq_true.mp v j (List.mem_range.mpr hj)
    simpa using h
  have hi {x i : ℕ} (h : 2*P ≤ i) : (wShuffle bs x).testBit i = false := by
    simp [wShuffle_bit,Nat.not_lt_of_ge h]
  refine ⟨?_,fun _ => land_M2 (fun _ => hi), fun _ => lor_M2 (fun _ => hi),?_,?_,?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 2*P
    · simp [wShuffle_bit,testBit_M60,h,(hh i h).2]
    · have hp : ¬i < P := by omega
      simp [wShuffle_bit,testBit_M60,h,hp]
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [wShuffle_bit,Nat.testBit_land]; cases decide (i < 2*P) <;> simp
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [wShuffle_bit,Nat.testBit_lor]; cases decide (i < 2*P) <;> simp
  · intro a; apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 2*P
    · simp [wShuffle_bit,testBit_M2,h,(hh i h).1]
    · simp [wShuffle_bit,testBit_M2,h]

def wSafe (bs : List (ℕ × ℕ)) := bs.all fun (i,m) =>
  decide (i < 2*P) && ((m &&& (if i < P then NGOAL else M60)) == 0)

theorem wSafe_valid {bs} (h : wSafe bs = true) : wValid bs = true := by
  have hn (j) (hj : j < 2*P) : wIndex bs j < 2*P ∧ (wIndex bs j < P ↔ j < P) := by
    induction bs with
    | nil =>
      have hP : 0 < P := by decide
      simp only [wIndex]; split <;> omega
    | cons a bs ih =>
      obtain ⟨i,m⟩ := a
      simp only [wSafe, List.all_cons,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      simp only [wIndex]
      split
      · rename_i hjm
        refine ⟨h.1.1,?_⟩
        have hv := congrArg (fun x : ℕ => x.testBit j) h.1.2
        by_cases e : i < P <;> by_cases e' : j < P <;>
          simp [← hNGOAL_def,e,e',testBit_M2,testBit_M60,hj,hjm] at hv ⊢
      · exact ih h.2
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨u,v⟩ := hn _ (List.mem_range.mp hj)
  simp [u,v]
theorem wShuffle_zero (bs) : wShuffle bs 0 = 0 := by
  apply Nat.eq_of_testBit_eq; simp [wShuffle_bit]
theorem wShuffle_full {bs} (v : wValid bs = true) : wShuffle bs M2 = M2 := by
  have h := (wShuffle_hom v).mapNot 0
  simpa [wShuffle_zero] using h

theorem live_map_retract {f g : ℕ → ℕ} (hf : Restriction f) (hg : Restriction g)
    (g0 : g 0 = 0) (g2 : g M2 = M2) {k s}
    (hs : ∀ w ∈ s, g (f w) = w) (hl : live bopP uopP M60 k s) :
    live bopP uopP M60 k (s.image f) := by
  have proper {z : ℕ} (hz : z ≠ 0 ∧ z ≠ M2) (hi : g (f z) = z) : f z ≠ 0 ∧ f z ≠ M2 := by
    constructor
    · intro h; exact hz.1 (by rw [← hi,h,g0])
    · intro h; exact hz.2 (by rw [← hi,h,g2])
  induction k generalizing s with
  | zero =>
    change s = {M60} at hl
    change Finset.image f s = {M60}; simp [hl,hf.goal]
  | succ k ih =>
    rcases hl with h | ⟨a,ha,b,hb,hab,z,hz,hfresh,r,hr,ht⟩ | ⟨a,ha,z,hz,hfresh,r,hr,ht⟩
    · exact Or.inl (ih hs h)
    · have hzo := Finset.mem_filter.mp hz
      have he : z = a &&& b ∨ z = a ||| b := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hzo.1
      have inv : g (f z) = z := by
        rcases he with rfl | rfl
        · rw [hf.mapAnd,hg.mapAnd,hs a ha,hs b hb]
        · rw [hf.mapOr,hg.mapOr,hs a ha,hs b hb]
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun h => hab (by simpa only [hs a ha,hs b hb] using congrArg g h), f z, ?_, ?_, r.image f, ?_, ?_⟩)
      · apply Finset.mem_filter.mpr
        exact ⟨by rcases he with rfl | rfl <;> simp [hf.mapAnd,hf.mapOr], proper hzo.2 inv⟩
      · intro hm
        obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp hm
        have e := congrArg g heq
        rw [hs _ hw,inv] at e
        exact hfresh (e ▸ hw)
      · simp [hr]
      · rw [← Finset.image_insert]
        apply ih _ ht
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact inv
        · exact hs _ (by rw [hr]; simp [hw])
    · have hzo : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by simpa [uopP,NT] using hz
      obtain ⟨rfl,hd⟩ := hzo
      have inv : g (f (M2 ^^^ a)) = M2 ^^^ a := by rw [hf.mapNot,hg.mapNot,hs a ha]
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f (M2 ^^^ a), ?_, ?_, r.image f, ?_, ?_⟩)
      · simpa [uopP,NT,hf.mapNot] using proper hd inv
      · intro hm
        obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
        have e := congrArg g he
        rw [hs _ hw,inv] at e
        exact hfresh (e ▸ hw)
      · simp [hr]
      · rw [← Finset.image_insert]
        apply ih _ ht
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact inv
        · exact hs _ (by rw [hr]; simp [hw])

def stockOf (k : ℕ) := ((List.range 12).filter (fun i => k.testBit i)).map (fun i => INP2P.getD i 0)
def allCuts := INP2P.sublists.filter (fun l => ncuts true l == M60)
def rawKeys : List ℕ := [2015, 2030, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3054, 3055, 3063, 3067, 3069, 3070, 3071, 3487, 3502, 3503, 3511, 3515, 3517, 3518, 3519, 3551, 3566, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3822, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3950, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4014, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4078, 4079, 4087, 4091, 4093, 4094, 4095]
def repKeys : List ℕ := [2015, 2030, 2031, 2039, 2043, 2045, 2047, 3039, 3054, 3055, 3063, 3067, 3069, 3071, 3487, 3502, 3503, 3511, 3515, 3517, 3519, 3551, 3566, 3567, 3575, 3579, 3581, 3583, 3807, 3822, 3823, 3831, 3835, 3837, 3839, 3935, 3950, 3951, 3959, 3963, 3965, 3967, 4063, 4078, 4079, 4087, 4091, 4093, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hAllCuts : allCuts = rawKeys.map stockOf := by decide +kernel
def perm0 : List (ℕ × ℕ) := [(0,0xfffff),(320,0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000),(321,0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000),(20,0xfffff00000),(40,0xfffff0000000000),(322,0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000),(60,0xfffff000000000000000),(323,0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000),(324,0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000),(80,0xfffff00000000000000000000),(325,0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000),(100,0xfffff0000000000000000000000000),(326,0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000),(120,0xfffff000000000000000000000000000000),(327,0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000),(328,0x10000100001000010000100001000010000100001000010000100001000010000100001000010000000000000000000000000000000000000000000000000000000000000000000000000000000000),(329,0x20000200002000020000200002000020000200002000020000200002000020000200002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000),(330,0x40000400004000040000400004000040000400004000040000400004000040000400004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000),(140,0xfffff00000000000000000000000000000000000),(160,0xfffff0000000000000000000000000000000000000000),(180,0xfffff000000000000000000000000000000000000000000000),(200,0xfffff00000000000000000000000000000000000000000000000000),(220,0xfffff0000000000000000000000000000000000000000000000000000000),(331,0x80000800008000080000800008000080000800008000080000800008000080000800008000080000000000000000000000000000000000000000000000000000000000000000000000000000000000),(240,0xfffff000000000000000000000000000000000000000000000000000000000000),(332,0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000),(333,0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000),(260,0xfffff00000000000000000000000000000000000000000000000000000000000000000),(280,0xfffff0000000000000000000000000000000000000000000000000000000000000000000000),(334,0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000),(335,0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000),(336,0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(337,0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(338,0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(300,0xfffff000000000000000000000000000000000000000000000000000000000000000000000000000),(339,0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def perm1 : List (ℕ × ℕ) := [(240,0xfffff),(332,0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000),(333,0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000),(260,0xfffff00000),(280,0xfffff0000000000),(334,0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000),(60,0xfffff000000000000000),(323,0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000),(324,0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000),(80,0xfffff00000000000000000000),(325,0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000),(100,0xfffff0000000000000000000000000),(326,0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000),(120,0xfffff000000000000000000000000000000),(327,0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000),(328,0x10000100001000010000100001000010000100001000010000100001000010000100001000010000000000000000000000000000000000000000000000000000000000000000000000000000000000),(329,0x20000200002000020000200002000020000200002000020000200002000020000200002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000),(330,0x40000400004000040000400004000040000400004000040000400004000040000400004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000),(140,0xfffff00000000000000000000000000000000000),(160,0xfffff0000000000000000000000000000000000000000),(180,0xfffff000000000000000000000000000000000000000000000),(200,0xfffff00000000000000000000000000000000000000000000000000),(220,0xfffff0000000000000000000000000000000000000000000000000000000),(331,0x80000800008000080000800008000080000800008000080000800008000080000800008000080000000000000000000000000000000000000000000000000000000000000000000000000000000000),(0,0xfffff000000000000000000000000000000000000000000000000000000000000),(320,0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000),(321,0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000),(20,0xfffff00000000000000000000000000000000000000000000000000000000000000000),(40,0xfffff0000000000000000000000000000000000000000000000000000000000000000000000),(322,0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000),(335,0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000),(336,0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(337,0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(338,0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(300,0xfffff000000000000000000000000000000000000000000000000000000000000000000000000000),(339,0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def perm2 : List (ℕ × ℕ) := [(20,0xfffff),(320,0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000),(321,0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000),(0,0xfffff00000),(40,0xfffff0000000000),(322,0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000),(80,0xfffff000000000000000),(323,0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000),(324,0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000),(60,0xfffff00000000000000000000),(325,0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000),(100,0xfffff0000000000000000000000000),(328,0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000),(120,0xfffff000000000000000000000000000000),(327,0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000),(326,0x10000100001000010000100001000010000100001000010000100001000010000100001000010000000000000000000000000000000000000000000000000000000000000000000000000000000000),(329,0x20000200002000020000200002000020000200002000020000200002000020000200002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000),(330,0x40000400004000040000400004000040000400004000040000400004000040000400004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000),(200,0xfffff00000000000000000000000000000000000),(160,0xfffff0000000000000000000000000000000000000000),(180,0xfffff000000000000000000000000000000000000000000000),(140,0xfffff00000000000000000000000000000000000000000000000000),(220,0xfffff0000000000000000000000000000000000000000000000000000000),(331,0x80000800008000080000800008000080000800008000080000800008000080000800008000080000000000000000000000000000000000000000000000000000000000000000000000000000000000),(260,0xfffff000000000000000000000000000000000000000000000000000000000000),(332,0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000),(333,0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000),(240,0xfffff00000000000000000000000000000000000000000000000000000000000000000),(280,0xfffff0000000000000000000000000000000000000000000000000000000000000000000000),(334,0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000),(338,0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000),(336,0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(337,0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(335,0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(300,0xfffff000000000000000000000000000000000000000000000000000000000000000000000000000),(339,0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def perm3 : List (ℕ × ℕ) := [(260,0xfffff),(332,0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000),(333,0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000),(240,0xfffff00000),(280,0xfffff0000000000),(334,0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000),(80,0xfffff000000000000000),(323,0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000),(324,0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000),(60,0xfffff00000000000000000000),(325,0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000),(100,0xfffff0000000000000000000000000),(328,0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000),(120,0xfffff000000000000000000000000000000),(327,0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000),(326,0x10000100001000010000100001000010000100001000010000100001000010000100001000010000000000000000000000000000000000000000000000000000000000000000000000000000000000),(329,0x20000200002000020000200002000020000200002000020000200002000020000200002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000),(330,0x40000400004000040000400004000040000400004000040000400004000040000400004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000),(200,0xfffff00000000000000000000000000000000000),(160,0xfffff0000000000000000000000000000000000000000),(180,0xfffff000000000000000000000000000000000000000000000),(140,0xfffff00000000000000000000000000000000000000000000000000),(220,0xfffff0000000000000000000000000000000000000000000000000000000),(331,0x80000800008000080000800008000080000800008000080000800008000080000800008000080000000000000000000000000000000000000000000000000000000000000000000000000000000000),(20,0xfffff000000000000000000000000000000000000000000000000000000000000),(320,0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000),(321,0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000),(0,0xfffff00000000000000000000000000000000000000000000000000000000000000000),(40,0xfffff0000000000000000000000000000000000000000000000000000000000000000000000),(322,0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000),(338,0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000),(336,0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(337,0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(335,0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(300,0xfffff000000000000000000000000000000000000000000000000000000000000000000000000000),(339,0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def perm : ℕ → List (ℕ × ℕ)
| 1 => perm1
| 2 => perm2
| 3 => perm3
| _ => perm0
def canonCode (k : ℕ) := (if k.testBit 9 && !k.testBit 6 then 2 else 0) + (if k.testBit 4 && !k.testBit 0 then 1 else 0)
def canonKey (k : ℕ) := (k ^^^ (if k.testBit 9 && !k.testBit 6 then 576 else 0)) ^^^ (if k.testBit 4 && !k.testBit 0 then 17 else 0)
def permOK (k : ℕ) : Bool :=
  let bs := perm (canonCode k)
  let f := wShuffle bs
  let l := stockOf k
  wSafe bs && l.all (fun x => f (f x) == x) && decide (l.toFinset.image f = (stockOf (canonKey k)).toFinset) && repKeys.contains (canonKey k)
def certPerm (k : ℕ) := if canonCode k == 0 then repKeys.contains k else permOK k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allPerms : rawKeys.all certPerm = true := by decide +kernel
theorem reduceRoot {k : ℕ} {l : List ℕ} (hl : l ∈ allCuts)
    (rep : ∀ a ∈ repKeys, live bopP uopP M60 k (stockOf a).toFinset → False)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  rw [hAllCuts] at hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  have h := List.all_eq_true.mp allPerms a ha
  unfold certPerm at h
  split at h
  · exact rep a (List.contains_iff_mem.mp h) bad
  · simp only [permOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    let bs := perm (canonCode a)
    let f := wShuffle bs
    have hv : wValid bs = true := wSafe_valid h.1.1.1
    have hinv (x) (hx : x ∈ (stockOf a).toFinset) : f (f x) = x :=
      beq_iff_eq.mp (List.all_eq_true.mp h.1.1.2 x (List.mem_toFinset.mp hx))
    have m := live_map_retract (wShuffle_hom hv) (wShuffle_hom hv) (wShuffle_zero bs) (wShuffle_full hv) hinv bad
    rw [h.1.2] at m
    exact rep _ h.2 m
def excludesSmart (k : ℕ) (av : List ℕ) : Bool :=
  av.sublists.all (fun l => !viable k l || !canReadOnce k l || !smart k l)

theorem excludesSmart_sound {k : ℕ} {av : List ℕ} (hn : av.Nodup) (he : excludesSmart k av = true)
    (hb : build bopP uopP M60 k av.toFinset) : False := by
  obtain ⟨S, hS, h⟩ := compress hb
  let l := av.filter (fun x => decide (x ∈ S))
  have hl : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have h' : live bopP uopP M60 k l.toFinset := hl ▸ h
  have nd : l.Nodup := hn.filter _
  have chk := List.all_eq_true.mp he l (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable nd h', canReadOnce_sound nd h', smart_complete k l nd h'] at chk

def checkPlan (budget : ℕ) (l : List ℕ) (keep p q : ℕ) : Bool :=
  let f := project keep p q
  let xs := survivors f l
  decide (p < P ∧ P ≤ q ∧ q < 2 * P) && decide xs.Nodup &&
    excludesSmart (budget - lost f l.toFinset) xs

theorem checkPlan_sound {budget : ℕ} {l : List ℕ} {keep p q : ℕ} (h : checkPlan budget l keep p q = true)
    (bad : live bopP uopP M60 budget l.toFinset) : False := by
  simp only [checkPlan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, hb⟩ := restrict_live (project_hom (keep := keep) h.1.1.1 h.1.1.2.1 h.1.1.2.2) bad
  apply excludesSmart_sound h.1.2 h.2
  rw [survivors_pool]
  exact build_mono hb (by omega)

def maskOf : ℕ → List ℕ → ℕ
  | _, [] => 0
  | s, x :: xs => (if s.testBit 0 then x else 0) ||| maskOf (s >>> 1) xs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refuteFromReps {budget : ℕ} (rep : ∀ a ∈ repKeys, live bopP uopP M60 budget (stockOf a).toFinset → False) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ budget)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (17607436889 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF 12 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 budget l.toFinset := hl_fs ▸ hlive
  have hc : l ∈ allCuts := List.mem_filter.mpr ⟨hl_sub, beq_iff_eq.mpr (ncuts1_of_live hlive')⟩
  exact reduceRoot hc rep hlive'

end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13.Routing
def coldForce {α : Type} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | x::xs, f => frcT x fun y => coldForce xs fun ys => f (y::ys)

theorem coldForce_eq {α : Type} (ws : List ℕ) (f : List ℕ → α) : coldForce ws f = f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih => simp only [coldForce,frcT_eq,ih]

abbrev Picker := ℕ → ℕ → List ℕ → ℕ
abbrev Projection := ℕ → ℕ × ℕ × ℕ

def projected (f : ℕ → ℕ) (l : List ℕ) : List ℕ := (survivors f l).dedup

theorem checkSubset {k : ℕ} {av : List ℕ} {test : List ℕ → Bool}
    (hn : av.Nodup) (ok : av.sublists.all test = true)
    (rule : ∀ x, x.Nodup → test x = true → live bopP uopP M60 k x.toFinset → False)
    (hb : build bopP uopP M60 k av.toFinset) : False := by
  obtain ⟨S, hs, h⟩ := compress hb
  let l := av.filter (fun x => decide (x ∈ S))
  have hl : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun a => a.2, fun a => ⟨List.mem_toFinset.mp (hs a), a⟩⟩
  exact rule l (hn.filter _) (List.all_eq_true.mp ok l (List.mem_sublists.mpr List.filter_sublist)) (hl ▸ h)

def guided (choose : Picker) (proj : Projection) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, k, l => !viable k l || !canReadOnce k l || !smart k l
  | d+1, dom, k, l =>
    if !viable k l || !canReadOnce k l then true else
    match choose dom k l with
    | 0 => !smart k l
    | 1 => match k with
      | j+2 => !(l == [M60]) && (kidsL (j+1) l).all (guided choose proj d dom (j+1))
      | _ => !smart k l
    | next+2 =>
      let (keep,p,q) := proj next
      let f := project keep p q
      decide (p < P ∧ P ≤ q ∧ q < 2*P) &&
        (projected f l).sublists.all (guided choose proj d next (k - lost f l.toFinset))

theorem guided_sound (choose : Picker) (proj : Projection) (d dom k : ℕ) (l : List ℕ)
    (hn : l.Nodup) (ok : guided choose proj d dom k l = true)
    (h : live bopP uopP M60 k l.toFinset) : False := by
  induction d generalizing dom k l with
  | zero => simp [guided, live_viable hn h, canReadOnce_sound hn h, smart_complete k l hn h] at ok
  | succ d ih =>
    simp only [guided, live_viable hn h, canReadOnce_sound hn h, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] at ok
    cases hx : choose dom k l with
    | zero => simp [hx, smart_complete k l hn h] at ok
    | succ action =>
      cases action with
      | zero =>
        cases k with
        | zero => simp [hx, smart_complete 0 l hn h] at ok
        | succ j =>
          cases j with
          | zero => simp [hx, smart_complete 1 l hn h] at ok
          | succ j =>
            simp only [hx, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at ok
            obtain ⟨child, hc, hnc, hchild⟩ := step_kidsL hn h ok.1
            exact ih dom (j+1) child hnc (List.all_eq_true.mp ok.2 child hc) hchild
      | succ next =>
        cases hp : proj next with
        | mk keep pq =>
          cases pq with
          | mk p q =>
            simp only [hx, hp, Bool.and_eq_true, decide_eq_true_eq] at ok
            let f := project keep p q
            obtain ⟨j, hj, hb⟩ := restrict_live (project_hom (keep := keep) ok.1.1 ok.1.2.1 ok.1.2.2) h
            apply checkSubset (List.nodup_dedup _) ok.2 (ih next (k - lost f l.toFinset))
            have he : (projected f l).toFinset = pool f l.toFinset := by
              simp [projected, ← survivors_pool]
            change build bopP uopP M60 (k - lost f l.toFinset) (projected f l).toFinset
            rw [he]
            exact build_mono hb (by dsimp [f]; omega)

theorem coldChunks_cover {α : Type} (f : α → Bool) (w n : ℕ) (l : List α)
    (le : l.length ≤ w*n) (hh : ∀ i < n, ((l.drop (w*i)).take w).all f = true) :
    l.all f = true := by
  induction n generalizing l with
  | zero => simp_all
  | succ n ih =>
    have h0 := hh 0 (by omega)
    simp only [Nat.mul_zero,List.drop_zero] at h0
    have ht : (l.drop w).all f = true := by
      apply ih
      · simp only [List.length_drop]; rw [Nat.mul_succ] at le; omega
      · intro i hi
        simpa only [List.drop_drop,Nat.mul_succ,Nat.add_comm w] using hh (i+1) (by omega)
    rw [← List.take_append_drop w l,List.all_append,h0,ht]
    rfl

def batch (test : List ℕ → Bool) (k : ℕ) (l : List ℕ) (i w : ℕ) : Bool :=
  coldForce l fun args => (((kidsL k args).drop (i*w)).take w).all (fun ws => coldForce ws test)
theorem byBatches {j : ℕ} {l : List ℕ} {test : List ℕ → Bool} {n w : ℕ}
    (hn : l.Nodup) (ng : l ≠ [M60])
    (bound : (kidsL (j+1) l).length ≤ w*n)
    (certs : ∀ i < n, batch test (j+1) l i w = true)
    (sound : ∀ c, c.Nodup → test c = true → live bopP uopP M60 (j+1) c.toFinset → False)
    (bad : live bopP uopP M60 (j+2) l.toFinset) : False := by
  obtain ⟨c,hc,nd,tail⟩ := step_kidsL hn bad ng
  have H := coldChunks_cover test w n _ bound (by
    intro i hi
    simpa only [batch, coldForce_eq, Nat.mul_comm i w] using certs i hi)
  exact sound c nd (List.all_eq_true.mp H c hc) tail
def hsum (salt : ℕ) : List ℕ → ℕ
  | [] => 0
  | v::vs => let x := (v % 4294967291); x*(x+salt) + hsum salt vs
def sig (salt k : ℕ) (l : List ℕ) := (hsum salt l + 843199*k) % 4294967291
def nthPacked (bits block : ℕ) (tab : ℕ → ℕ) (i : ℕ) :=
  (tab (i/block) >>> ((i % block)*bits)) % (2^bits)
def probe (bits n : ℕ) (tab : ℕ → ℕ) (h i : ℕ) : ℕ → ℕ
 | 0 => 0
 | d+1 => let v := nthPacked bits 16 tab (i % n)
          if v == 0 then 0 else if (v >>> 12) == h then v % 4096 else probe bits n tab h (i+1) d
def expandMask (m : ℕ) : ℕ :=
  (if m.testBit 0 then 0xfffff else 0) ||| (if m.testBit 1 then 0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 2 then 0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 3 then 0xfffff00000 else 0) ||| (if m.testBit 4 then 0xfffff0000000000 else 0) ||| (if m.testBit 5 then 0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 6 then 0xfffff000000000000000 else 0) ||| (if m.testBit 7 then 0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 8 then 0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 9 then 0xfffff00000000000000000000 else 0) ||| (if m.testBit 10 then 0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 11 then 0xfffff0000000000000000000000000 else 0) ||| (if m.testBit 12 then 0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 13 then 0xfffff000000000000000000000000000000 else 0) ||| (if m.testBit 14 then 0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 15 then 0x10000100001000010000100001000010000100001000010000100001000010000100001000010000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 16 then 0x20000200002000020000200002000020000200002000020000200002000020000200002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 17 then 0x40000400004000040000400004000040000400004000040000400004000040000400004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 18 then 0xfffff00000000000000000000000000000000000 else 0) ||| (if m.testBit 19 then 0xfffff0000000000000000000000000000000000000000 else 0) ||| (if m.testBit 20 then 0xfffff000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 21 then 0xfffff00000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 22 then 0xfffff0000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 23 then 0x80000800008000080000800008000080000800008000080000800008000080000800008000080000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 24 then 0xfffff000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 25 then 0x100001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 26 then 0x200002000020000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 27 then 0xfffff00000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 28 then 0xfffff0000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 29 then 0x400004000040000400004000040000400004000040000400004000040000400004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 30 then 0x800008000080000800008000080000800008000080000800008000080000800008000080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 31 then 0x1000010000100001000010000100001000010000100001000010000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 32 then 0x2000020000200002000020000200002000020000200002000020000200002000020000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 33 then 0x4000040000400004000040000400004000040000400004000040000400004000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 34 then 0xfffff000000000000000000000000000000000000000000000000000000000000000000000000000 else 0) ||| (if m.testBit 35 then 0x8000080000800008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0)
end PEqualNP.Outside.V_meta_124947__k13.Routing

namespace PEqualNP.Outside.V_meta_124947__k13
namespace WithNot
def ok (k u : ℕ) (ws : List ℕ) : Bool :=
  viable k ws && canReadOnce k ws &&
    (if u == 0 then ncuts false ws == M60 else if u == 1 then ChainPrune.allows ws else true)
theorem ok_sound {k u : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : countedLive bopP uopP M60 k u ws.toFinset) :
    ok k u ws = true := by
  unfold ok
  simp only [live_viable hn (eraseCount h), canReadOnce_sound hn (eraseCount h), Bool.true_and]
  split_ifs with h0 h1
  · have e := beq_iff_eq.mp h0
    subst u
    simp [ncuts0_counted h]
  · have e := beq_iff_eq.mp h1
    subst u
    exact ChainPrune.allows_sound h
  · rfl

def walk1 : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ => reach1)
   (fun k prev u ws => Routing.coldForce ws fun l =>
      if !ok (k+2) u l then false else
      if l.length == k+3 then smart (k+2) l else
      orB (isGoal l) (orB (bScan (u != 0) (k+2) (prev u) l)
                        (u != 0 && uScan true (k+2) (prev (u-1)) l)))
def walk : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => isGoal l
  | k+1, u, l => walk1 k u l

theorem walk_sound : ∀ k u ws, ws.Nodup → countedLive bopP uopP M60 k u ws.toFinset → walk k u ws = true := by
  intro k
  induction k with
  | zero => intro u ws hn h; exact nopt_complete 0 ws hn (eraseCount h)
  | succ k ih =>
    cases k with
    | zero => intro u ws hn h; exact reach1_complete hn (eraseCount h)
    | succ j =>
      intro u ws hn h
      change (Routing.coldForce ws fun l =>
        if !ok (j+2) u l then false else if l.length == j+3 then smart (j+2) l else
        orB (isGoal l) (orB (bScan (u != 0) (j+2) (walk (j+1) u) l)
          (u != 0 && uScan true (j+2) (walk (j+1) (u-1)) l))) = true
      rw [Routing.coldForce_eq]
      simp only [ok_sound hn h,Bool.not_true,Bool.false_eq_true,ite_false]
      split
      · exact smart_complete _ _ hn (eraseCount h)
      · rw [orB_eq,orB_eq,isGoal_eq]
        by_cases hg : ws = [M60]
        · simp [hg]
        · simp only [beq_eq_false_iff_ne.mpr hg,Bool.false_or,Bool.or_eq_true]
          rcases countedStep hn h hg with ⟨c,hc,nd,ch⟩ | ⟨hu,c,hc,nd,ch⟩
          · left
            unfold bScan
            rw [outerAux_eq,len_eq,List.any_eq_true]
            exact ⟨c,hc,ih _ _ nd ch⟩
          · right
            simp only [Bool.and_eq_true, bne_iff_ne]
            refine ⟨by omega, ?_⟩
            unfold uScan
            rw [uAux_eq,len_eq,List.any_eq_true]
            exact ⟨c,hc,ih _ _ nd ch⟩
end WithNot
end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped Classical
section MoreCount
variable {α : Type} [DecidableEq α] {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
theorem countBudget {k n u : ℕ} {av : Finset α} (h : countedBuild bop uop goal k u av) (hle : k ≤ n) :
    countedBuild bop uop goal n u av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem countAllowance {k u v : ℕ} {s : Finset α} (h : countedBuild bop uop goal k u s) (le : u ≤ v) :
    countedBuild bop uop goal k v s := by
  induction k generalizing u v s with
  | zero => exact h
  | succ k ih =>
    rcases h with a | ⟨a,ha,b,hb,n,z,hz,t⟩ | ⟨a,ha,z,hz,hu,t⟩
    · exact Or.inl (ih a le)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,n,z,hz,ih t le⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,by omega,ih t (by omega)⟩)
end MoreCount
theorem countSub {k u : ℕ} {r s : Finset ℕ} (h : r ⊆ s)
    (hb : countedBuild bopP uopP M60 k u r) : countedBuild bopP uopP M60 k u s := by
  induction k generalizing r s u with
  | zero => exact h hb
  | succ k ih =>
    rcases hb with skip | ⟨a, ha, b, hb, hne, z, hz, tail⟩ | ⟨a, ha, z, hz, hu, tail⟩
    · exact Or.inl (ih h skip)
    · exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hne, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)
    · exact Or.inr (Or.inr ⟨a, h ha, z, hz, hu, ih (Finset.insert_subset_insert _ h) tail⟩)

theorem countRestrict {f : ℕ → ℕ} (hf : Restriction f) {k u : ℕ} {s : Finset ℕ}
    (h : countedLive bopP uopP M60 k u s) :
    ∃ j, j + lost f s ≤ k ∧ countedBuild bopP uopP M60 j u (pool f s) := by
  induction k generalizing s u with
  | zero =>
    change s = {M60} at h
    subst s
    have hd : ¬ Dead M60 := not_or.mpr hM60_proper
    refine ⟨0, by simp [lost, hf.goal, hM60_proper.1, hM60_proper.2], ?_⟩
    change M60 ∈ pool f {M60}
    have hd' : ¬ Dead (f M60) := by rw [hf.goal]; exact hd
    simpa only [hf.goal] using pool_mem (Finset.mem_singleton_self M60) hd'
  | succ k ih =>
    rcases h with h | ⟨a, _, b, _, _, z, hz, fresh, r, rfl, tail⟩ |
      ⟨a, _, z, hz, fresh, hu, r, rfl, tail⟩
    · obtain ⟨j, hj, hb⟩ := ih h
      exact ⟨j, by omega, hb⟩
    · obtain ⟨j, hj, ht⟩ := ih tail
      let s := insert a (insert b r)
      have ha : a ∈ s := by simp [s]
      have hb : b ∈ s := by simp [s]
      have hr : r ⊆ s := fun w hw => by simp [s, hw]
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a (insert b r)
      have hcb := lost_le f b r
      rcases bin_restrict hf hz with ⟨simple, hc⟩ | ⟨da, db, ne, hz'⟩
      · have hv : Dead (f z) ∨ f z ∈ pool f s := by
          by_cases d : Dead (f z)
          · exact Or.inl d
          · rcases simple.resolve_left d with e | e
            · exact Or.inr (e ▸ pool_mem ha (e ▸ d))
            · exact Or.inr (e ▸ pool_mem hb (e ▸ d))
        exact ⟨j, by omega, countSub (pool_sub hr' hv) ht⟩
      · have hv : pool f (insert z r) ⊆ insert (f z) (pool f s) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inl ⟨f a, pool_mem ha da, f b, pool_mem hb db, ne,
          f z, hz', countSub hv ht⟩)⟩
        simp only [charge, da, db, ite_false, Nat.add_zero] at hca hcb
        omega
    · obtain ⟨j, hj, ht⟩ := ih tail
      have hr : r ⊆ insert a r := Finset.subset_insert _ _
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a r
      have hn : f z = M2 ^^^ f a := by
        have hmem : z ∈ ({M2 ^^^ a} : Finset ℕ).filter (fun x => x ≠ 0 ∧ x ≠ M2) := hz
        have he : z = M2 ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).1
        rw [he, hf.mapNot]
      by_cases dz : Dead (f z)
      · exact ⟨j, by by_cases da : Dead (f a) <;> simp [charge, da] at hca <;> omega,
          countAllowance (countSub (pool_sub hr' (Or.inl dz)) ht) (by omega)⟩
      · have da : ¬ Dead (f a) := by
          rintro (e | e) <;> apply dz <;> simp [Dead, hn, e]
        have hz' : f z ∈ uopP (f a) := by
          simp only [uopP, NT, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨hn, not_or.mp dz⟩
        have hv : pool f (insert z r) ⊆ insert (f z) (pool f (insert a r)) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inr ⟨f a, pool_mem (Finset.mem_insert_self _ _) da,
          f z, hz', hu, countSub hv ht⟩)⟩
        simp only [charge, da, ite_false, Nat.add_zero] at hca
        omega

theorem refuteCounted {budget u : ℕ} (rep : ∀ l ∈ allCuts, countedLive bopP uopP M60 budget u l.toFinset → False) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ budget) (hnots : PEqualNP.NotBracket.notCount C ≤ u)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (17607436889 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have uses : (C.gates.filter (fun (g : Gate) => decide (g.op = GateOp.not))).length ≤ u := by
    rw [← show PEqualNP.NotBracket.notCount C = (C.gates.filter (fun (g : Gate) => decide (g.op = GateOp.not))).length from ?_]
    · exact hnots
    · unfold PEqualNP.NotBracket.notCount
      congr 2
      funext g
      by_cases hg : g.op = GateOp.not <;> simp [hg]
  have hb := countBudget (to_countedBuild C.gates hF 12 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin u uses) hs
  obtain ⟨S, hS, hlive⟩ := counted_compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : countedLive bopP uopP M60 budget u l.toFinset := hl_fs ▸ hlive
  have hc : l ∈ allCuts := List.mem_filter.mpr ⟨hl_sub, beq_iff_eq.mpr (ncuts1_of_live (eraseCount hlive'))⟩
  exact rep l hc hlive'

end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13
namespace WithNot

def permitted (d u k : ℕ) (l : List ℕ) (pick : ℕ → ℕ → List ℕ → ℕ) : ℕ :=
  if d == 0 then 0 else pick u k l

def projectOK (proj : Routing.Projection) (i k u : ℕ) (l : List ℕ) : Bool :=
  let (keep,p,n) := proj i
  let f := project keep p n
  let av := Routing.projected f l
  let j := k-lost f l.toFinset
  decide (p < P ∧ P ≤ n ∧ n < 2*P) && av.sublists.all (fun c => !ok j u c || !walk j u c)

theorem projectOK_sound {proj : Routing.Projection} {i k u : ℕ} {l : List ℕ}
    (cert : projectOK proj i k u l = true) (h : countedLive bopP uopP M60 k u l.toFinset) : False := by
  cases eq : proj i with
  | mk keep pair =>
    cases pair with
    | mk p n =>
      simp only [projectOK,eq,Bool.and_eq_true,decide_eq_true_eq] at cert
      let f := project keep p n
      obtain ⟨j,hj,run⟩ := countRestrict (project_hom (keep := keep) cert.1.1 cert.1.2.1 cert.1.2.2) h
      let av := Routing.projected f l
      have he : av.toFinset = pool f l.toFinset := by simp [av,Routing.projected, ← survivors_pool]
      let t := k-lost f l.toFinset
      have b : countedBuild bopP uopP M60 t u av.toFinset := by
        rw [he]; exact countBudget run (by dsimp [t,f]; omega)
      obtain ⟨S,hs,hl⟩ := counted_compress b
      let c := av.filter (fun x => decide (x ∈ S))
      have ec : c.toFinset = S := by
        ext x
        simp only [c,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
        exact ⟨fun a => a.2, fun a => ⟨List.mem_toFinset.mp (hs a),a⟩⟩
      have hv : countedLive bopP uopP M60 t u c.toFinset := ec ▸ hl
      have nd : c.Nodup := (List.nodup_dedup _).filter _
      have chk := List.all_eq_true.mp cert.2 c (List.mem_sublists.mpr List.filter_sublist)
      change (!ok t u c || !walk t u c) = true at chk
      simp [ok_sound nd hv, walk_sound t u c nd hv] at chk

def scan (pick : ℕ → ℕ → List ℕ → ℕ) (proj : Routing.Projection) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, k, u, l => !ok k u l || !walk k u l
  | d+1, k, u, ws => Routing.coldForce ws fun l =>
      if !ok k u l then true else
      match pick u k l with
      | 0 => !walk k u l
      | 1 => match k with
        | j+2 => !(l == [M60]) &&
            !bScan (u != 0) (j+2) (fun c => !scan pick proj d (j+1) u c) l &&
            (u == 0 || !uScan true (j+2) (fun c => !scan pick proj d (j+1) (u-1) c) l)
        | _ => !walk k u l
      | i+2 => projectOK proj i k u l

theorem scan_sound (pick : ℕ → ℕ → List ℕ → ℕ) (proj : Routing.Projection)
    (d k u : ℕ) (ws : List ℕ) (hn : ws.Nodup) (cert : scan pick proj d k u ws = true)
    (bad : countedLive bopP uopP M60 k u ws.toFinset) : False := by
  induction d generalizing k u ws with
  | zero => simp [scan,ok_sound hn bad,walk_sound k u ws hn bad] at cert
  | succ d ih =>
    simp only [scan,Routing.coldForce_eq,ok_sound hn bad,Bool.not_true,Bool.false_eq_true,ite_false] at cert
    cases ep : pick u k ws with
    | zero => simp [ep,walk_sound k u ws hn bad] at cert
    | succ a =>
      cases a with
      | succ i => exact projectOK_sound (by simpa [ep] using cert) bad
      | zero =>
        cases k with
        | zero => simp [ep,walk_sound 0 u ws hn bad] at cert
        | succ j =>
          cases j with
          | zero => simp [ep,walk_sound 1 u ws hn bad] at cert
          | succ j =>
            simp only [ep,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at cert
            rcases countedStep hn bad cert.1.1 with ⟨c,hm,nd,ch⟩ | ⟨hu,c,hm,nd,ch⟩
            · have en := cert.1.2
              rw [bScan,outerAux_eq,len_eq,List.any_eq_false] at en
              exact ih _ _ c nd (by simpa using en c hm) ch
            · have en : uScan true (j+2) (fun c => !scan pick proj d (j+1) (u-1) c) ws = false := by
                have hu' : u ≠ 0 := by omega
                simpa [hu'] using cert.2
              rw [uScan,uAux_eq,len_eq,List.any_eq_false] at en
              exact ih _ _ c nd (by simpa using en c hm) ch

end WithNot
end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13.WithNot
def poolList (l : List ℕ) (keep p n : ℕ) := Routing.projected (project keep p n) l
def chosen (j u : ℕ) (l : List ℕ) := l.sublists.filter (fun a => ok j u a)
theorem byProjection {k u : ℕ} {l : List ℕ} {keep p n j : ℕ}
    (hp : p < P) (hn : P ≤ n) (hn' : n < 2*P) (hj : k-lost (project keep p n) l.toFinset ≤ j)
    (rule : ∀ a ∈ chosen j u (poolList l keep p n), a.Nodup →
      countedLive bopP uopP M60 j u a.toFinset → False)
    (bad : countedLive bopP uopP M60 k u l.toFinset) : False := by
  let f := project keep p n
  let av := poolList l keep p n
  have inv : av.toFinset = pool f l.toFinset := by simp [av, poolList,Routing.projected, ← survivors_pool,f]
  obtain ⟨v,hv,hb⟩ := countRestrict (project_hom (keep := keep) hp hn hn') bad
  have b : countedBuild bopP uopP M60 j u av.toFinset := by rw [inv]; exact countBudget hb (by omega)
  obtain ⟨S,hs,hl⟩ := counted_compress b
  let a := av.filter (fun w => decide (w ∈ S))
  have he : a.toFinset = S := by
    ext w; simp only [a,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hs h),h⟩⟩
  have nd : a.Nodup := (List.nodup_dedup _).filter _
  have h : countedLive bopP uopP M60 j u a.toFinset := he ▸ hl
  exact rule a (List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,ok_sound nd h⟩) nd h

abbrev Tagged := ℕ × List ℕ
def children (j u : ℕ) (l : List ℕ) : List Tagged :=
  (((outerKids (u != 0) (j+2) l.length l l [] 0).map (fun c => (u,c))) ++
   (if u == 0 then [] else (uKids true (j+2) l.length l l [] 0).map (fun c => (u-1,c)))).filter
     (fun e => ok (j+1) e.1 e.2)

theorem byChildren {j u : ℕ} {l : List ℕ} (hn : l.Nodup) (ng : l ≠ [M60])
    (rule : ∀ a ∈ children j u l, a.2.Nodup → countedLive bopP uopP M60 (j+1) a.1 a.2.toFinset → False)
    (h : countedLive bopP uopP M60 (j+2) u l.toFinset) : False := by
  rcases countedStep hn h ng with ⟨c,hc,nd,hv⟩ | ⟨hu,c,hc,nd,hv⟩
  · apply rule (u,c) _ nd hv
    exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),ok_sound nd hv⟩
  · apply rule (u-1,c) _ nd hv
    have nz : u ≠ 0 := by omega
    have notz : (u == 0) = false := beq_eq_false_iff_ne.mpr nz
    unfold children
    simp only [notz,Bool.false_eq_true,ite_false]
    exact List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩),ok_sound nd hv⟩

def rejectTag (pick : ℕ → ℕ → List ℕ → ℕ) (proj : Routing.Projection) (d k : ℕ) (e : Tagged) :=
  scan pick proj d k e.1 e.2

theorem ofIndex {α : Type} {l : List α} {Q : α → Prop} (h : ∀ i : Fin l.length, Q (l.get i)) :
    ∀ a ∈ l, Q a := by
  intro a ha; obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha; exact hi ▸ h i
end PEqualNP.Outside.V_meta_124947__k13.WithNot

namespace PEqualNP.Outside.V_meta_124947__k13
theorem countedMap_retract {f g : ℕ → ℕ} (hf : Restriction f) (hg : Restriction g)
    (g0 : g 0 = 0) (g2 : g M2 = M2) {k u s}
    (hs : ∀ w ∈ s, g (f w) = w) (hl : countedLive bopP uopP M60 k u s) :
    countedLive bopP uopP M60 k u (s.image f) := by
  have proper {z : ℕ} (hz : z ≠ 0 ∧ z ≠ M2) (hi : g (f z) = z) : f z ≠ 0 ∧ f z ≠ M2 := by
    constructor
    · intro h; exact hz.1 (by rw [← hi,h,g0])
    · intro h; exact hz.2 (by rw [← hi,h,g2])
  induction k generalizing s u with
  | zero =>
    change s = {M60} at hl
    change Finset.image f s = {M60}; simp [hl,hf.goal]
  | succ k ih =>
    rcases hl with h | ⟨a,ha,b,hb,hab,z,hz,hfresh,r,hr,ht⟩ | ⟨a,ha,z,hz,hfresh,hu,r,hr,ht⟩
    · exact Or.inl (ih hs h)
    · have hzo := Finset.mem_filter.mp hz
      have he : z = a &&& b ∨ z = a ||| b := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hzo.1
      have inv : g (f z) = z := by
        rcases he with rfl | rfl
        · rw [hf.mapAnd,hg.mapAnd,hs a ha,hs b hb]
        · rw [hf.mapOr,hg.mapOr,hs a ha,hs b hb]
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun h => hab (by simpa only [hs a ha,hs b hb] using congrArg g h), f z, ?_, ?_, r.image f, ?_, ?_⟩)
      · apply Finset.mem_filter.mpr
        exact ⟨by rcases he with rfl | rfl <;> simp [hf.mapAnd,hf.mapOr], proper hzo.2 inv⟩
      · intro hm
        obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp hm
        have e := congrArg g heq
        rw [hs _ hw,inv] at e
        exact hfresh (e ▸ hw)
      · simp [hr]
      · rw [← Finset.image_insert]
        apply ih _ ht
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact inv
        · exact hs _ (by rw [hr]; simp [hw])
    · have hzo : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by simpa [uopP,NT] using hz
      obtain ⟨rfl,hd⟩ := hzo
      have inv : g (f (M2 ^^^ a)) = M2 ^^^ a := by rw [hf.mapNot,hg.mapNot,hs a ha]
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f (M2 ^^^ a), ?_, ?_, hu, r.image f, ?_, ?_⟩)
      · simpa [uopP,NT,hf.mapNot] using proper hd inv
      · intro hm
        obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
        have e := congrArg g he
        rw [hs _ hw,inv] at e
        exact hfresh (e ▸ hw)
      · simp [hr]
      · rw [← Finset.image_insert]
        apply ih _ ht
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact inv
        · exact hs _ (by rw [hr]; simp [hw])
end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem countedFromReps {k u : ℕ}
    (localRep : ∀ a ∈ repKeys, ¬ countedLive bopP uopP M60 k u (stockOf a).toFinset)
    {l : List ℕ} (hl : l ∈ allCuts) : ¬ countedLive bopP uopP M60 k u l.toFinset := by
  rw [hAllCuts] at hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  have cert := List.all_eq_true.mp allPerms a ha
  unfold certPerm at cert
  split at cert
  · exact localRep a (List.contains_iff_mem.mp cert)
  · simp only [permOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at cert
    let bs := perm (canonCode a)
    let f := wShuffle bs
    have hv : wValid bs = true := wSafe_valid cert.1.1.1
    have inv (x) (hx : x ∈ (stockOf a).toFinset) : f (f x) = x :=
      beq_iff_eq.mp (List.all_eq_true.mp cert.1.1.2 x (List.mem_toFinset.mp hx))
    intro h
    have translated := countedMap_retract (wShuffle_hom hv) (wShuffle_hom hv)
      (wShuffle_zero bs) (wShuffle_full hv) inv h
    rw [cert.1.2] at translated
    exact localRep _ cert.2 translated
theorem allCountedAtLeast
    (localRep : ∀ a ∈ repKeys, ¬ countedLive bopP uopP M60 12 1 (stockOf a).toFinset)
    (C : Circuit) (hF : FanInTwo C) (hnot : PEqualNP.NotBracket.notCount C ≤ 1)
    (rep : PEqualNP.Represents.Represents (fun i j : Fin 6 => Nat.testBit 17607436889 (6 * i.val + j.val)) C) :
    13 ≤ C.size := by
  by_contra small
  exact refuteCounted (u := 1) (fun _ hl => countedFromReps localRep hl) C
    (fun g hg => ⟨(hF g hg).1,(hF g hg).2,by simp [NT]⟩) (by omega) hnot rep
end PEqualNP.Outside.V_meta_124947__k13

namespace PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag
structure Row where
  budget : Nat
  nots : Nat
  bank : List Nat
  cut : Nat
  pos : Nat
  neg : Nat
  remain : Nat

def Reject (k u : Nat) (ws : List Nat) := ¬ countedLive bopP uopP M60 k u ws.toFinset

structure Data where
  length : Nat
  row : Nat → Row
  lookup : Nat → Nat → List Nat → Nat
  receipt : Nat → Nat → Nat → List Nat → Bool

def matchRow (r : Row) (k u : Nat) (ws : List Nat) : Bool :=
  k == r.budget && u == r.nots && decide (ws.toFinset = r.bank.toFinset)

theorem match_sound {r : Row} {k u : Nat} {ws : List Nat} (known : Reject r.budget r.nots r.bank)
    (valid : matchRow r k u ws = true) : Reject k u ws := by
  simp only [matchRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  obtain ⟨⟨hk,hu⟩,he⟩ := valid
  unfold Reject at *
  rwa [hk,hu,he]

def accept (g : Data) (i k u : Nat) (ws : List Nat) : Bool :=
  let j := g.lookup k u ws
  if j < g.length then decide (j < i) && matchRow (g.row j) k u ws
  else g.receipt (j-g.length) k u ws

theorem accept_sound {g : Data} (rcpt : ∀ j k u ws, ws.Nodup →
    g.receipt j k u ws = true → Reject k u ws)
    {i k u : Nat} {ws : List Nat} (nd : ws.Nodup)
    (prior : ∀ j < i, Reject (g.row j).budget (g.row j).nots (g.row j).bank)
    (ok : accept g i k u ws = true) : Reject k u ws := by
  simp only [accept] at ok
  split at ok
  · obtain ⟨hj,hm⟩ := Bool.and_eq_true_iff.mp ok
    exact match_sound (prior _ (of_decide_eq_true hj)) hm
  · exact rcpt _ _ _ _ nd ok

def valid (g : Data) (i : Nat) : Bool :=
  let r := g.row i
  decide r.bank.Nodup &&
    if r.cut == 0 then
      match r.budget with
      | 0 | 1 => !(walk r.budget r.nots r.bank)
      | q+2 => !(r.bank == [M60]) &&
          (children q r.nots r.bank).all (fun e => Routing.coldForce e.2 (accept g i (q+1) e.1))
    else
      let f := project r.cut r.pos r.neg
      decide (r.pos < P ∧ P ≤ r.neg ∧ r.neg < 2*P ∧ r.budget-lost f r.bank.toFinset ≤ r.remain) &&
        (chosen r.remain r.nots (poolList r.bank r.cut r.pos r.neg)).all
          (fun ws => Routing.coldForce ws (accept g i r.remain r.nots))

theorem valid_sound {g : Data} (rcpt : ∀ j k u ws, ws.Nodup →
    g.receipt j k u ws = true → Reject k u ws)
    (all : ∀ i < g.length, valid g i = true) (i : Nat) (hi : i < g.length) :
    Reject (g.row i).budget (g.row i).nots (g.row i).bank := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have ok := all i hi
    let r := g.row i
    change Reject r.budget r.nots r.bank
    change (decide r.bank.Nodup && _) = true at ok
    have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    have good := (Bool.and_eq_true_iff.mp ok).2
    have prior (j) (hj : j < i) : Reject (g.row j).budget (g.row j).nots (g.row j).bank := ih j hj (by omega)
    by_cases cut : r.cut = 0
    · simp only [show (g.row i).cut = 0 from cut,beq_self_eq_true,ite_true] at good
      change (match r.budget with
        | 0 | 1 => !(walk r.budget r.nots r.bank)
        | q+2 => !(r.bank == [M60]) && (children q r.nots r.bank).all
            (fun e => Routing.coldForce e.2 (accept g i (q+1) e.1))) = true at good
      cases he : r.budget with
      | zero =>
        intro h
        have z := walk_sound _ r.nots r.bank nd h
        rw [he] at good
        simpa [z] using good
      | succ k =>
        cases k with
        | zero =>
          intro h
          have z := walk_sound _ r.nots r.bank nd h
          rw [he] at good
          simpa [z] using good
        | succ q =>
          rw [he] at good
          have ss := Bool.and_eq_true_iff.mp good
          intro h
          apply byChildren nd (by simpa using ss.1) _ h
          intro e hm en
          exact accept_sound rcpt en prior (by simpa only [Routing.coldForce_eq] using List.all_eq_true.mp ss.2 e hm)
    · simp only [show ((g.row i).cut == 0) = false from beq_eq_false_iff_ne.mpr cut,ite_false] at good
      have z := Bool.and_eq_true_iff.mp good
      have limits := of_decide_eq_true z.1
      apply byProjection limits.1 limits.2.1 limits.2.2.1 limits.2.2.2
      intro a ha an
      exact accept_sound rcpt an prior (by simpa only [Routing.coldForce_eq] using List.all_eq_true.mp z.2 a ha)
end PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag

namespace PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast
def words (i : ℕ) : ℕ :=
  (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x3a00000003600000003200000002e00000001e78000001e00000001b00000001a00000000e380000002800000002000000000fc0000000f80000000f00000000ec0000000e80000000e40000000d80000000d40000000c80000000c00000000b80000000ac00000008000000007800000007000000006c000000054000000050000000040000000038000000003f else 0x10010400004136104004104d84004104104000fc0000000fbe000000f82000000f80f80000f80000000f40000000f00000000efb000000ec0000000db6000000d80000000d40d40000d40000000cb2000000c80c80000bae000000b8000000098000000083b00000080040000080000000003f00000003ef8000003e00000003bec000003b80000003b40000003b000) else (if i < 3 then 0xc20835820c20830a60c208308208208208207f041fff049fc2f49049fc22490497c2a490497c22490492c2f490492c2a490492c2249041041fff041041041040000d4004000000003f00000003e00000003c00000003a00000002c000000020ea082002083e82002082082002003e820020020820020020800010f90410010e90410010410410010010ed0010010410 else 0x1a613d1a61a60861a618683ffc618683d986186806fc61868069861868065861868061a6186806186145fc5fff13f904fff13f104fff104fc4fff104f8410410413ef8410413e104104104f841041041041041040041040047840ff0fffff0fe0830a60c30fffff0c30c3fff0c2f830a60c2f830820c2803f820c28035820c20bff820c20bdf820c20934820c2083f82)) else (if i < 6 then (if i < 5 then 0x2092ca2492092c2a492092c22592092c224920927e25920927e249209248fc9209248a49209248259209248249209242a4920924224920820820820003e20020003e00020003c200200000f802000002002000000001fe8071a61c7fc7fff1c71fffff1c68071a61c68071861c6187f861c61871861c613d1a61c613d1861c61051861c60875861bf186fff1a6ec61a6 else 0x40003b000400039000400010400400000ec04000004004000000003e608f1a637f34dfff30d37e34d30d34c34d3041041042cbfcb2cb2cb2cb2cb2c280b5822c208bd822c2083d822c2083082209fca249209fc8a49209fc8259209fc8249209fc22492097fa2592097ca2492097c8fc92097c8a592097c8a492097c82592097c82492097c2a49209348ec9209348a49) else (if i < 7 then 0x41054041041043e41041043e400410410f90410410410410410400410400d5041040055041040041041040040041003b41041003b01041003a400410010ed0410010c104100106d0410010410410010400410010010410000550410000410409fc82494097c82594097c824940937a249409348ec9409248249400ed040040043b40040041b400400410400400400400 else (if i < 8 then 0x43c40040041d77675d41d75475d419fd0659419fc82594197d86594197d0a594197d06594197c8a594197c26594197506594196c2e59419650659419648bd9419648259419642bd9410fbe410410f90f90410f90410410f90400410f90010410f80410410f10410410f00410410f00400410e90410410e90010410d40d50410d40410410790410410780410410700410 else 0x619658659619648bd9619648a596196482595a6ed65a65a653d5a65a64bf5a65a64965a659683f5965968165965868061865800160005800000005500004105497c2a4954000054054000000053f514fff51d7d475d514f9451451453e5145145145145145140145140145145005000005000000004d34fffff4d2f934924d2493492459fc26594596c2659451451fff)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0x82003a82082003a800820020ee0820020820820020800820000d60820000820820000560819b60a5980083b80080082080080080080079e78000079041041078400478478001e00078000078078000000071c7000007000007007000000006c001b0006c0000000680000000619fda659619fd8659619fc26596197da6596197d8e596197d86596196c26596196c2259 else 0x869ac2f69869ac2a6986187ffff83e820800820fbe820820fbe800820fa0820820fa0800820d40d60820d4082082083efa082083e82082083e80082083e02082083cf2082083c82082082e820820820820820820800820800f20820800d60820800c2082080082082080080082080056082003e82082003e02082003cf2082003c82082003bee082003b82082003b800) else (if i < 12 then 0xa2083e820a20820a20a208208209e69a77a69e68271a69bf9a6fff9a68a69a69a68a61a69a683ffe69a683f9a69a6826fe69a68269a69a68261a69a68249a6965fe5fff93ffe4fff93f93ffff93f924fff9268245a692493e9249249249248e38fffff8e28bffa28e28bf7a28e28bd7a28e28a38a28e28a37a28e283f5a28e283d7a28e28237a28e28230a2869fc2a69 else 0xbe28b34a2be28ab8a2be28334a2be282b8a2bc680f186bc68071a6bc6806186bc608f186bc6087186bc2d8b082bc2b93482bc28030a6bc20bf582bc20bd482bc2093582bc2093482bc208bd82bc208b082b84104104b00000000ae28ab5a2ae282b8a2ae282b5a2a29ffea69a29fe8a69a29afea69a29a7ea69a29a7ea59a29a68a69a29a68a59a297fea69a297e8a69)) else (if i < 15 then (if i < 14 then 0xd80036000d80000d80d69fc2a69d69ac2a69d60d40820d60800d60d60800820d60000020d50d40410d50400410d50000410d492c2249d40d40000d40000d40d40000000d3fd34fffc80000000c30fbec30c30fb0c30c30f00c30c30d40d70c30d40c30c30c3ec30c30c30c30c30c00d70c30c00c30c3003bc30c30030c30c00c30c00c00c00c00be28bfca2be28b3ca2 else 0xf10f10410f10f00410f10410410f10400410f00f00000f0003c000f00000f00f00000000efbeffefbef0030c30ee003b820ee0020ee0ee0020820ee0020800ed003b410ed0010410ec0ec0000ec0820800ec0800000ec003b000ec0000ec0ec0000000ea0020820e90410010e80000000e40000000e39e68a79db68365b6da6cb65a6da0036020da0020820da0020020) else (if i < 16 then 0xfc1fffffffc1fc1ffffc0000000fbe820800fa9fe8a69fa9a68a69fa0fa0820fa083e820fa083e020fa0820820fa0820800fa0800fa0fa0800820f94514514f94514014f90f90410f90410410f90400410f89248249f8413e104f84104f84f84104104f80f80000f8003e000f80000f80f80000000f40f40000f40800800f40000000f2083c820f20820f20f20820820 else (if i < 17 then 0xfe28bd7a2fe28bd0a2fe28a38a2fe28a37a2fe28a30a2fe283d7a2fe283d0a2fe282b8a2fe28230a2fd683f596fd6816596fcbfcb2cbfcb2cb2cbfc683f186fc68071a6fc6807186fc6806fc6fc68061a6fc6806186fc6187f86fc6187186fc6087186fc5fc5ffffc283d082fc280b082fc2803082fc20bf582fc20bd082fc2083f82fc2083582fc20830a6fc2083082 else 0xffffc1ffffff924fffffbeffefbfe68a61a6fe68269a6fe64bf5a6fe64965a6fe613d1a6fe60861a6fe28bf0a2)))))
def wordsAt (i : Nat) := Routing.nthPacked 36 32 words i
def cuts (i : ℕ) : ℕ :=
  (if i < 1 then 0xa20a16596016014019269a60269a800a3cf3cf3cf5001479e78079ea0028f3c03cf3d40051e78001e7a820a38e38038e5041471c00071ca0000db6036db7430f1b01b6db02861e36000db6050c5069a01a680a0050b2cb2c02d400a165805805a82002aaaa02aad0400555000555a0850a28a00a29400500fbefbefa800a01f01f7df50c5003e03ef80a0000076077df7400500ebaebaea862801d01d74050028036db6db6a005006c06db6d400a00cb2cb2ca80140190196595001402ebaebaea00c804d30134d40050038e38e3a800a0070071c700000000000000 else (if i < 2 then 0xa0029f7df7c07d40053efbe03efa800a7df01f7df50014fbe03e03ea2079e81e81e8141053cf3cf3cf2820a79e78079e51050f3cf00f00a0829e78079e7940003bec0efbee861e77d81df6050000efb03bafba0001df6001df7430f3b03befb02800a75d75d75d50014ebaeba03aa0029d74075d7543143ae80eba02840073c81cf3cd0800e79000e79a0029b7df7db7d400a36db6db6da80146db01b6db50028db6036036a0051b6c001b6d410035d75035d682006baea02bad0400d75000d75a0801aea000aeb431932032cb202800a5d75d75d750014baebae02e else 0x2800a7df7df7df50c50fbefbef80))
def cutsAt (i : Nat) := Routing.nthPacked 55 32 cuts i
def anchor (i : ℕ) : ℕ :=
  (if i < 1 then 0xfc2a86d92c2e86e128270007994e378961b85d0dc2504e4000000000421032786784809b00000000008010a3b49609013600000003cca71da4d0c012026e00000007a94e3b4db1742404dc0000000003ec6e1562e84809b001e6538db2586e1803a09013900000f31b64b0dc2e870120270000000082e00538db0dc2404dc00f32aaa71b64b0ba1b84809c800007d98336c6e1743709013800000f3a9c4b0dc2e86e12027000001f6538db2ac5d0942404e0000000000000ec292929ae0928000000000001d8541272b81250000000000eeaa2a81b657024c0000000001d86054433ca804980000000003bea8aa07493e0930000000000761ac531492701260000000000eca927413842024c0000000001dc52521270350498000000000000a71204186a0928000000000001ca4e4cb1f01150000000394a12828b19e3b822e0000000000008354133c2304540000000e52788b9aa3b84608b8000000000755d333c7708c116000000000112ba68b19e10022c00001ca4f0d533c7b1dc20046000000010ac1a9e19e1184008b8000000000001c74fccf2201050000000000004209e19e0f820a00000000019731c4a1081f0418000000000000e32e46797c07a8000000000001963cc480c80e50000000000c71fc2407c1881cc000000000000638fd3f01e039400000000000103a1a7c03c07280000000006c55e52ce335c0d60000000000d8a94a49ae2c81ac0000000001b152d49390540358000000000374dcb62718a806b00000000006d95652cd71500d600000000009d272658ae2801ac00000006c55f578d71502f035c0000000dca926b8a81805e06b80000000000000066cf80740c40000000000003307a85a0e818a0000000001a16414f4702c029800000000032a788901583805300000000007293c350790800960000000362a49c66b8a806810e00000000000058d2e32ca201d4000000000000b3a5c7092a03a80000000000021748ca5068075000000000000000959965100c80000000000000012c3809e0190000000000388b9a526803202b00000000000000043ccb16004400000000000000083a0c7a00680000000000000019d3dc170053faa71b6498b82909e130280050014e36c6e1704f0ec26050009 else (if i < 2 then 0x40c8419e53848a000000000205809093ac980918000000000400769b64c8dc12300000001e65392636cab18024700000003dea71da6d92c30048e000000000203538ab1b86009180000000003cca7156378ba123000007995936c961c46f1742480000100ab0a69b44b8a62704900000000534ec25c6814c4e091c00003cca69b4560bc2989c12400000001ff7f994324450fc2470000000418a712c438c01b848e00002037994e2586e1803709200000000f5a9c4b0de2e86e12380000001ef36c991b85d0dc24700000a69b44b8bc2d8a61b849000001e66094d368681383709200000000faa004b8bc2706e123800007995936c961b86009424800000003949e22c678fa3d840e0000000000005b8c41f87408140000000e52dc9a9823f0e810380000000000020e4ecce1cc2050000000000bc9823f0e819840c00000007293c348cf1dc23081c000000000332230822004610300000000000020a398db2841f5000000000000390729404103ea000000071d3b338891d84c07dc000000000000cb98c218840fa800000000000209668450fc1f500000000000029c588dc1883ca00000000000063c480f0310794000000000000d7a6e5c9700ea8000000000715936451d0ac1c600000000000031a8f0c215838a000000000000640f20f02b0714000000000000b0a606794a0da8000000000001624b92333c1a50000000000002f8b2a5c52834a0000000001685953236ca506980000000004410d9c44c9300d30000000000001614c4a51b01a50000000000002f0b7a5260832a000000000000001735c0bd0650000000000000bdae29414c0c2800007d54d3689714c4e0dc158003fa6d926370b8290761302920000000002047d1f33a89404d80000000003f0c430a6d8c009b00000001e65555436cab18013700000003ccb4aa87692c30026e000000079985555543b45d04dc0000000f42a8a71da4b0ba09b800007995b550db2586f17413800000003ccc42a8558dc2e826e00000000000084cc51244404d40000000000010a1942488409a800000000000214320471001350000000000f52a86d8ba1b826c00001e65514e36c6e1743704e000000000029c490dc2e86e09b000007994e36c961743a094138 else 0xc4a28899f28000000000000002086f9393d9000000000000000384e01f259200000000000000087d6735ca240000000000e52eea0a2c678f6c0000000001c74ecd32908c1d98000000000000e5280670f039a8000000000001e65192233c6550000000000f32c8a299a528c8c00000000000079949494aa1894000000000000f7292751283128000000000799885a4db2ac6060000000000f330aaa9da4b0c0c0000000001f85a55b36c961818000000000000f32a85590e3028000000000001f7548ad1b45f50000000000d8abea49c62b0a8c000000079958534dd25c6a14dc0000000002a6999d84b8d027300000001e6534da25c6714c4e700000002baa99d84b8bc2989ce0000000001484b4e727469135800000000027c67148448ec26300000000000018c521204144b5000000000101aa84b10e3006ec0000000000007e1851b8600dd40000000f330ab49b6370c01bb8000000000798db2647017437600000003eaa69b44d8d42986ee000000057553368971a04e0ddc000000100a9a6e92e2989c1bb8000054d3336897178531383780000000000a41ac4e8d63486ac0000000000004d8c11f8740d14000000000000004429a98619a00000000007293530c801d033600000004429a986608fc3a066e0000000001b1578d7158550bd80000000d8a96a49ae2b0a817b80000000000000089d923c02a40000000000003c6600fe1b04ea0000000001f8550db2ac6009580000000f32a86d92c3006e12b80000001e8538db2585d0dc257))
def anchorAt (i : Nat) := Routing.nthPacked 103 64 anchor i
def bankCode (i : ℕ) : ℕ :=
  (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x79c6f16cc800555bd3e0018433d08005553d3e0006f374fc00618cf427e586074cde361c07290000017d1c007e41f470000007e70000007f4700071574d400000ff330008f17ccc005fc1f330017f03dc8000003f410000007ca4001c15f35000703b8cc004c0175400070578d4000007f710000007d50000003f79000386ece000184f633000701ddc8000f81b5e000001fdc8002383f720000007d7c00000ff72000002fdc80023c2f72000b1158cc002207772000001fdcc00220b772000ac6e8e0000001f5e000ac668e0000003f7a8746f04d5800220677c0000007d5c005545e721bc61350fc0055467910000007e48005549e72000881ba04007e41f936188819a04005545e73000000fe4c001845c470006f0da08001847c47001550b9e8000001f9d000007fd3c000000f10 else (if i < 2 then 0xd337889d434c1e220000037888007505e22001d137888005d8de220000337888ce1f0360c0020e36888001f03a210017536888000007b6b000001fdac00508dc22001750ae9c005089c22000780ee9c008382ba70007c07098005dc2ba7000000be9c000003fa70002435c89d409097227507807c84000841f24000000fc900072c3f21000000fc84000007f21000d61d48517090d722000241edac0050cd722734243548942090d522001420f4840009057270000007c9800090f522358780f4840045c6f25000001bc9400358352185cd60d484000007f25000001fd98000003f65000007fc00000000f520014f5fd3c0079c7f33001f71fccc002387f330017e0fccc005f81f72000b61bccc002d83772000921f4cc002483e7279d8417ccc00000df3479d5a1eccde72b07b33 else 0xbc31c88007303b21001cc15c9dcc5082d24000bc14c9c004f8d7227513e05c893e1e03b210013e0ec85424f897220013e15c9c004f8e7220000935c8800348c7220007b34c88000001f2800023354880034cd722750d305c88d31e03b21000d30ec851734cc722000000fc154234c9722000d315c9c0034ce722750d309c880000cd7221e0030ec854200c97220000339c88000003f0c0007a35c88001e83b210007a34c89421e893220002235c8800088572700022354887808839210000037c88007509f22001d417c88007501f220007c0dc8c005d8d7220020e36c88001f03b210020e1ec8a0e50839220017536c880045cdb225091726c8800508dd220014227489a65089d228394226488001f01d266987c074997750899220007c1d89c001f07c27000003fc88004f8de22)) else (if i < 5 then (if i < 4 then 0x1420f491a6508d522001a515c9e0e508d522508780e484005d457270013d17c9c004f477270014225c89d65089722001d625c89d1508972272d420ac84005082b21001421ac84007345727000211dc9c000005727001d615c9c007445727001a615c9c0083857270007807498005dc57270000017c9c008385d2700117074980000077270020e0dc9c000007f27000003dc8800750b722001d41dc88007503722000d60f49000748d722001d139c8800838f322000d60ec8400358732184cd60e486103583b21001cd3d48800508f522508d60e48400508b522000d60749a103581d26001422f48800000e722001d429c8800748e7220020e38c8800358332185cd60cc86133583121001cd39489cd358312100142394894235831210014229488003581926001cc35c89d47301722 else 0xbb35c8800458d322000c035488000001f1d000bd3588800694d722751a505c8800030d6220020e35c89d41e03b21750780ac85d11e03b21001cb0ec862672c3b21751cb0ac84007503b21001d40ac84008383723001cb1ec84007443b21841cb0ec84001e03b21898780ec84001e07b21000000ec84008983b21000001ec84006943b21899a50ac84000303a21002130ec84008403b210017535c8800898d7220022615c89d45d497227517505c89cb5d43b21001750ec840045cd7227511725c89d445c57220007807c8c000003f230021635c89cb45c3b21001170ec857545cd322001cd35c89d47345722751cd05c88007343b210014235c8800758d7227514225c89d4508172272d420ec84005083b21735423548800508d52275942354880075057277514215488005081d24) else (if i < 6 then 0xfd9c003141f69000c505da4004dc1f670013703da8004dc1e6700137039a8000d41f690000007e28005bc1f670000007da8007f9fd000013507a0de54d41e83001e507a0da34d41e83001a307a0e234d41a8388d3502a0d3546c1a837993507a0c000001f83001fe7ec00004a80e52001fe7dc00005bc175389d6f05d4e275bc07537116f05d4dc45b817535bd2b05d4d6f30c17535bcc30554e295bc17530022905d4db15bc17535ed6f05d4c005bc1f530000007d4c007f9ef0072c7903da1d308417a574c7903da1d31e40768001cb07da0000001f680013c07e94000001fa5001fe7b80000000d722001d435c88007509722899d425c89d67509722001d415c8a267505722759d415c8800750172275dd405c88001e03723000210f491d57501722001d135c89d47441722 else 0x3143415da4c50846387740c505da4003145769470c515da4002045f690011c17da5192045b692043416da4c520453690008116da51c2045b694dc34179a5cb4dc1f6772d370799c0072c3f87000001fe1dcb4643787001191ce1cc40d05769001cb0de1c000007387002251ce1dcb46837870011a1ce1c000003f880d434179a4810d45a690003517da4000d07d69000341bda4003146769000811ada4000d06d6931434195a4003146569204341a5a400204696943c34175a4820d05d6900034175a400084698772c2806d9c0072c3587000001c61c000d05e6973dcb0799c0073c1e6772da40799c007405e69741cf0719c002045e6900081169a5cf2044a6973c810519c000d06e69000811a9a4000005f69001cf07da40073c1d6700137179a4004dc4e69000001fda4004d81f67))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x17e14006dc1f850016017e140057c5d85000000f618000003f86000571f02c000002f9b000000fe6c006c83f11000001fc44000000f04000300bc58000c4760b000311b82c000002f16530311b82c000003f160003c7fc04001383b8b000000be596b1383b8b4b84e0ee2c005ac2f96000000fe58000003f8b7f8537fc00001341f600004d03d80000001f600014f6fd3dc82240f1f7282005c81ca2240f1f7288901c7c007201f1f0000007c7c004f41f200000007c80007f9ff000003417da5cf72c1f6773d3607d9c0073c1f6772da407d9e220d05b69000211be1c000846b87890211ae1c008907387001cb0fd9d190d05f69464211ae1c007405f697413607d9dcb0a01f67001ce07d9dcb0a81e6772c7606d9c000a04f69001ce0759c000a84e69000c517da5193145769 else 0x14a0f460001543d180014c1542d48158500b5305a1b82c001683b18530300bc5c005302f175305a1c4454a1682d145854c1a82d6153027175303013c2db24e40704001b201c10000246b856c93901810000c06f0b368301b82c003687b11000da16c45b73682b1144ccd00c1000368760b6e8da0d82d4c368740b000da0bc5cda16871113685a14444003687b85000cd03c10da0c0660b000da1ac44003684b116d0da0ac44003682f16394da1a444003683e16368300ac5c003682b173685a18444003640b043685a10444da0c03b16000da1ce14003340b040c0031b82c0000c7b11000030bc5c5a00c711152c301b82c0052c760b000000fc5c000385f85000571ec445a15c71110014a1bc494a15c5b120005716c480015c760b001601d82d5f15c720b000001fe14003907685) else (if i < 10 then 0x1be14445ba1680b0b001b703c5c005842f175845a14444005846a0b001611c444005845111001030bc5c0040c6a0b001030ac5c006cc0f17444d800c10001686b0b000d802c11b30c06e0b001b31ec44006cc760b6e9b30d82c006cc5b850011103810006cc3b110011101c10000387b856ec301b82c004440f046c94c16c44005307b116dd4c0ec44006d83d136a0300ec59a70c03b166d40e1e614004480d04530510ec44000003f135314a16c48005305f126d14c1b82c000000f036d14c0ec45585306e0b55d4c1b82d575304f12001b207c50000003f146c9ab06c51b25841d140014c1f82db7530360b000000fc614c0c0760b6d14c0d82d57530560b0014c1d82c006ec760b0014c07c55ba530360b6e14c0d82c006b03b16000291d82c006ac3b166d54c1c82d4c144360b else 0x1f82c006e85e0b001ba0f82c006e81e0b000d80dc54006ac6e0b001b71d82c006dc3e0b001b70d82c0069c760b001b51e82c001443e0b0015f1e82c0040c7a0b001021d82c006cc3e0b000001fc2c001587a0b000301d82c006d0760b001b40d82c0055c760b000001d82c006e8760b0000007c54000003f15001ba0d82c005283715001b81d82c006e0360b001ab1d82c006ac660b001b51c82c00144360b0015f1d82c0057c720b0015f1582c003907512001031d82c0040c720b001b30d82c00000770b380560241000394760b168301b82c00168760b0005a1b82c0016879116dc5a0b82c0040c6e0b40c5a1982c0040c660b0015f0bc5db31682e0b0005a1bc2c001582f17000300bc5c000002f170005a1c444006f871116ec5a1c4445b16871110005a14445be1685111)) else (if i < 13 then (if i < 12 then 0xfe6400000ff6f0003cfec040013c3e748a84f0f9d000003ff010000007e50000f3f701000000fdd0003ec3774000001fdd0000f3f601000301b82c006c87b11001b216c45bb6c85b116e83013c2db21585311000001ec44006f47311001bc1e444006ec7b110000016c44006f453116f9bd14444006f059116f9bc14444000245b11001b901c11b70c06e0b001b70ec45a70c06e0b69c301982db50c06a0b000510ec44001483b110014a17c480057c5b110014a16c480057c73110015f14c456157c6a0b5855f14444005843b180000017c48000007f12408301b82db74082b11408301a82d020c0660b6d0301b82c006d06e0b001b40ec45b455c2e0b55c301b82c0055c6e0b6f1570b82c0055c791100157164456155c51110014a0dc51ab55c660b585571a82c000c07e0b else 0x3fd40000e8fc5017c252f941fd7d8776f17c543ddb8000e0bf77808541ddb9e7574f76f8095d39dbde71ace76f1ac253e940000007f8f1ac543cdb959260ef75000003fddde71ac7d773b49833dd400000ff75000251fe61e7538bf8c001e72fe31e7614af8c79d5b2fa31e717c3f8d000001fe34000e05f9a17c4f1f66800378ee77000001fe69e75383f6d000001fdb400260bf6e000003fdb954260be6e001e70fe39855509e6e79d5b0fa39e717c7e500005f2f940000007f98000682f14000260ef75001e73ddbde73b4f56f79ced2d5bc0013cf76f0006b39dbc0017c77760006b1d5d800000bf8c000000fe5c00578bf8c000003fe30000007f97000ed37a309c17c6e50000000fe3c690947e50000001fdd8001a4b78c001540f9d8000007f8e000693ce30003b46e8e) else (if i < 14 then 0x1550b9e8000001f9d0006f4fcd5f03703f33001eb0fcd4007ac6f370010b4fcd4007cc3f35804dc0dcce0142c37350000007c64003b8fb377c0ee0eccc000001f630009717ce9f33b82b337c86001df90b3b91b350000007c6a013b87337000000fcf0000001f7e000000fdf8001c53d3579c9a0fcd1eb2682f34001e70fdc0000007f70001eb0ddc0007cc37700009a178e8000001f5b42c9a4b8d4000001f5a002010edc10b2682e360000007dfc000003f7d0000007d90ee268da370000007d84000003f90000003fcdc000001f0f250537fc00861383b8b400860ae2c002182f9622c4e0ee2c001383b8b000000be596b1383b8b4b84e0ee2c005ac2f96000000fe58000003f8b2184e0ce2d00218238b0014f7bd3c0011c07100003cffc05e713cf76f17c253f9409c17cee50 else 0x79d8417ccc00000df3479d5a1eccde72b07b3379c6f16cc800555bd3e0018433d08005553d3e0006f374fc00618cf427e586074cde361c07290000017d1c007e41f470000007e70000007f4700071574d400000ff330008f17ccc005fc1f330017f03dc8000003f410000007ca4001c15f35000703b8cc004c0175400070578d4000007f710000007d50000003f79000386ece000184f633000701ddc8000f81b5e000001fdc8002383f720000007d7c00000ff72000002fdc80023c2f72000b1158cc002207772000001fdcc00220b772000ac6e8e0000001f5e000ac668e0000003f7a8746f04d5800220677c0000007d5c005545e721bc61350fc0055467910000007e48005549e72000881ba04007e41f936188819a04005545e73000000fe4c001845c470006f0da08001847c47)))) else (if i < 22 then (if i < 18 then (if i < 16 then 0x395ecd4003bd5b35000265fcd4970e0ef323b82656cd4003b9db350012c01c18000985f49554ee6acf800001ff35000141fe00000201f59554265f4d4000000f07001e71fcfc00000ff3f000ac3acfc00001ef3e000003fd006109976353b8266a8e0000007f81000613d8fc000003f82000265f8d6010987635000001fe00000001f59000265f4d4000000f020006f5bcd40079cbf340014f2fcd000000bf34001eb5bcd4007ac6f358046f59cd4007ac3f360006f0fcd8000007f36000000fcf55a1bd6b350015a2ecd0ee1bd6b35000001fce9e73b85b33000001dcea013b85333000003fd0800000df42000000fd0c003b8cd4200155154e8001c56d35000712b4d00079c7f33001f71fccc002387f330017e0fccc005f81f72000b61bccc002d83772000921f4cc002483e72 else (if i < 17 then 0x37061398cd302981358000615d8d4000e06f7b48061598d4000001f58000dc2ddc8003b9ea38000001fdec00000777b0000007e84003b87b7c000001bdf0002b06b7b0000007d58000003f56000001fdf0000007b7c000d80768800000777c0000007e88003703b7a0000003ea0000007e81000613d0fc007c03e81001861da05896185a4c001891ea440048076810000007e90008103e810021b05828005a87e815a8613d0fdf05a83e81001551ee4400184f848001550be79f01847848624613c1216a184f848000000fe780079c1f9e0015c0f680003705e4b3b8613c0fc005545e7b001f00792d273705a4b0000017930000003e82001f007930006245e4c00189169300049c5e4c00127169300049c564c0020407930005a85e4c0016a0fa09f05a81e4c001550f680000003fa0 else 0x624613c52000570374d000dc17d2daf5556938370611b528ee05cb9480000017d2c007e45f4b001f907d2c006bc5f4b0018617d2c001846d4a7e4610b528000007f4b0015617d2c0025c5f4c0012715d2c006185f4c2b0172e520000005f4c001f917d30007e41f4c001aa17d30006245f4c0018916d3000554374d0012715d30005a85f4c001e807930000007f4c001e80fa05e82900ba4554616d4d4005587e81558613d0fdf05583e81618381e93186185b435558613e120005582f9e570616c0d5895706a4c558dc1792df05581e4b000dc0f67c005585e4b7e5560792df15581e4b000611f128000003f9f000971f930006186e4c000001f930007e43e4c001f00f930006247a4c001891b930df185573526c6159cd4000007f3b000007bce0003c1ab38001555b4e1565556c38)) else (if i < 20 then (if i < 19 then 0x644f307834ee2695a3553c9a0b8f0000001f55000000fd54001857f353b86156cd4001857e35804611d8d4ee1857a35002010fdecee1855a35002010ddec0087c1609000615dcd497184a7344806155cd5634bc0f08000a607560003b9eb38000ee6ace1553b9ab380000007c24000000f09000ac7ace00049dab38000ac72ce000184b332000141ddf1552b1cb38360a306424004bc07a8000d802c28007a02f7c0013005d59e918477357a4ee2ace1551857735554614dcd461094f53f0002517d2d560945e4b558611b12555185b635000141fa05e7184f53f000613d4fdaa0507e81618141fa0586184d34261861394fd896185b4c000000fd35896186a4c4803815d2cdc0e0774b000000fe8c610e0f9480000007c28000001e0a0000003c2800184f948570613c4fdaf184e948 else 0x1fd280025c774a554ac6e4d5862b1a9350005e1f531562b0e93f7c05e0f53189555a935624ac6a4d40037d7f353b8df56cd40037d5f35804df19cccf037d5b350009b5bcd4ee26d6b350005e1ecede926c6d357a49b0f4e80026c5b49000165dcd4ee05973353b81654cd4000e973350003b5f4d40019de5380000007c70000ed7b350020139ce0003c17b35000f056cd6013c06333001e91f50000554fd40001552f5020155465380000007c38000003f0e5543b6e4d4007a17f3579cee3accc007a17e350012d0381c00370ef330012d01c1c003757f35374972bcd0ee3755b3579cdd1ecc800374bb32000dd57cd5f73742f333bcdd56cd5e73745b32000000fce4002697f353b89a56cd4002697e357c09a1f8d5e72686e348049a1d8d60126866340018105dfcee2697a35) else (if i < 21 then 0x1f00bd24007780f2d001de07cb4003706f4a49cee35509e83b8793f000ee2ad20003b8d93f001f10bd24000002f2d000000fcb40025c6f4a000001bd29273b8ab480012713d28003a81d30000b41752c000001f46001e80bd24000000f06000ac2ed20002b0f93f7c0ac1e4fc002802f2f001272ed20dc2801d30001272ad20002801d30618ac35508002d05d4c0021403d15e82b0793f000ac35508002b0e93f7c1550e4c8000002f2f000000fcbc003707b470018935509272b0d5420012735508003701d300012716d1c000001f30000b517530000001f457a1550e4c8d828c0906001e81f4fc00555bd35001563f4fdf0554bd35619556b4d400619bd35000000fcb800558fb480015c6e4d589571a935554ee6e4d5f05582f49000dc1dd280025c5f4a558ee364fdf15582f49 else 0x14f3ed2000568bb480015a3e4fd5a555b935554ee5e4d5f73b8793f610ee355080079c3f49001f90fd24007dc2f49001e103cb5e27840f2d001e107cb5843b8ab480018413d28006105f4a554ee764d5552b17935554972e4c9842b0d542000ac3d509f95547932001552e4c956554b932620ac3550800620d542621556a4d5552b1e935000d802c1c00555fd35001554fcd6015543735554ee4ecd5553b91b35001550bcf1553b99b35001e91f4fc003706f49000001bd240076c0f2d001db07cb5e9554bd35001556fcd4005553d35000003f4fc007c07d3f619554f4d400618d742625863550989619a935555204f4d400480d74251125094b9554811d355112508cb9552d135350000007d1000000fb480015c3e4fc007c07b48001893cd20003b8bb48000ee3e4fdf03b8793f))) else (if i < 26 then (if i < 24 then (if i < 23 then 0xac5ecd40025cfb327c0971ecc80049d7b350012756cd400498272c79d841ecca0125c73328052718ccde72d073327a0971ecc8002b16f35001e71ecc800000fb32001672ccc800000ff32000002ecc8007f0bb32001fc2acc800878b332001f92e4c8000000fa9000002f4c8007c07b3279d881ecc800620bb32001885acd400620ab3279d271ecc80049d6b350000007cc5e749c5b32000ab074c5e759c7332684fc02c35e74107332001042ccc9e72d47332000b52ccc8007a07b32001e71f4c8006800702000675dcd4ee19d7335000000fc34ee19d533579c671ccc8007a57d350000003eac007a47f357a4ee1ecd4000945f49000001fd25e95547d35001555fcd4005557d350014f3f4fc007dc7d3f001f71ed21f7554bd35611554f4d400610d742621843550984555ad35 else 0x534e90d4a9a93b95b357b8ee5acd4ee2387b353b8921e4d5843b96b3549cee5acd5203b95b35804ee5ccd6013b87b35804ee1ccd5053b97335410ee5ccd5043b95b35410ee54cd4ee370eb33000ee57cd5ea3b86b33001dc074addc5341d2b000ee56cd5f73b91b353b89732cc9f13b95b357c4ee1accc0077c1d2b77d4d074adae3b95b35001ae56cd400000372c000000fcb1ee3b94b353b88e1accc002481f49610ee56cd5843b94b35610ee46cd5273b95b3549cee52cd4003a41d31804ee54cd4007dc2f3c000000bd38000003f4e804ee1accc0053c2f3c001840bcf000610177e001840ddf94f49c2f3c49cee0ccd9673b9533567c4901c69053b95b35414ee54cd4ee2d15335001e717d240063007ab554ee56cd4f03b95b3553cf00bcf0003b8eb333bcee56cd4003b9ab3e) else (if i < 25 then 0x1f01fcd4006a57f35001a957cd4007b96f350008e1fcd4002c07735000921f4d4002407f35001845fcd40025cef34001845bcd400000ef34621845acd400620eb34001844fcd4004817f357c1201bccc000003f2a001205bcd4004815f35002015dcd60125ca734804dc398cc000000faa002011fcd60159c3735001d801e1000804773587a010dcd4000000f848049719cd0000002f5c000000fd72014807735001200fcd8003401b088052019ccc000001f08812011d8d61b8680607001675dcd59d11c0719001674fcd4000000f84001045fcd40041177354109729cd0004115f35000b45dcd4002d16f35001ea5ecd4007a87f350015a5ecd55a25cab32000ee5fcd4003b97b357dcee4ecd4ee25ceb323b8972acc8006b97b357c0ee56cd5f03b87b357c0ee1accc003a4352a else 0x1bc613d0fc005546f91001f90be44007ac3e81554dc279c96a1bc7e81000001fe45eb5a83e81000881fa05862207681571555e0e1eb18478485a95c5e0e088184f8480006f17930001bc3e8262555560e2041bc1e4c5a86f17930006245e910008817931892205a4c190387e8e000190fd6c1bc641fa046f0997f35568263ecdc001c97f35554dc4fcf800001ff3e1c4265f4d4001bcff401c0265f8d400098f7780e0267e8e000000ff6c0006f1fe04001bd7735000972dcd0007ac7735000ee6cce00025c733a000ac74ce0001bcb332000007dce0490bc0b0f000705d8d4003703d79000005fcd4007dd3f357a4972b4d00070007a9001f71fcd56725ca7347098b01c640025caf34001fb2bcd1fc7ecab328789729cd21970807197e8972acc8007dcbd3f001f70fcfc007c17f35)) else (if i < 28 then (if i < 27 then 0x554dc2f4cde73747f332686f5f8d5f02687e337ac9a1f8d49a1bd6f352685e75ce09a1bd6e350014f1fdc00053c5f707ac9a1b8d40053c3f9053c71159c0701bd7e357ac701f8d4001c17f35804701dcd4ee1c15b35554704fcd4000e0bf48000003fd20df1c15f351c03b5ecd4dc1c0ee33000705f8d4003707f71804701d8d400000f778000dc0fde4721c17e35000003fde0721c1ec3e1bc615f8d5eb1847e3521c615d8d400178fd6c000387ece1550e17b38554385e4e15c55579385586f1fa05eb5583e81571565e0e0001bc7e4c1c4615dcd400001ff38370613d8cde81bc3e811c0615d8d4000e1fa38238383e8e17e0e07a382d8611d8d4920e0f8387ac615d8d5eb1847635000dc2fdc8881857635000003f5b0002b1fa38000ac768e0003703f7a000881bdf0001bc7e81 else 0x7c06f1f4fdf05543d332386f1f4fd803703d330018637d09f96183d347ad554f4d4007ac7d3f5b5554f4d4001bcfb487c06f1ad20007ac7b48554ee3e4dd553b8b9373b86f364fc007ac2f49554ac3e4ddeb2b0793f000ac37508ac1bce93f0018937509551bdbd357ad552f4d55c1bdb93525c6f17d29eb5582f49558ac3750800095fd3e7acdf1bcce0137c773326c6f5bcd5eb26c6f355689b36cdc000003f1e7a49b0fd08711bd7d357ac711f4d4b71c56d35000715fcd4007b47f35804711dcd5e91c47d35554714f4d49b1c56d35000715f4d5f71c47d3525c712b4d1f01c46d337b4711f4d50c1c55d35000000fc6cb81c56d351c8715f4d46f0ed7d350005e7dce1eb0ec7b35002013dce1e9178f5385543b3e4ddeb0ec793f000dc3fccc003b8fb33000000fcac000003d2b) else (if i < 29 then 0x3fcd1e725c7f34001eb5fcd5eb25caf347acdc1fccc007ac7f357ac971bcd0005b17f350010b5fcd5e742c7f33000b75fcd4b71bd6f357acb71bcd6011bd7735805eb1dcd6013707f33804dc1dccc0025c7f3621c6f5dcd40021d7f350020c1fcd60121c77357a8dc1fccd5a1bd7b35568972ecd15a1bd3f350015a3ecde015687b37568874ecd4ee1bd7b35000971fce90b3b95b35804ee3cce1e73b87f3379cee1eccc0025c773a434ee56cd6013b873333b8971ccd8ac1bd7b357ac971ecc9e72dc7b322b06f5bcd5e71bc7b3279c6f2ecc8001bcbb322386f1ecc97e1bc3b322486f1e4c9eb79c7b32000735fcd4ee1cd5b351bc675dcd5e93707f337a55a1ecdc0025cff420018437d096c5553d35569553e4dd551bd3f357ad550fcd40025cdf420006f3f4fdf05553d3e else 0x6f0f3ff01000a51fd8a1229437622948d1d588007203f95350a51b98a121341da6000000fe98002a87e622a88d1d188a505876622948c1cd89c823039952a88c1c988002947d62000001fd88002945f62848a505d88002943f62000000fe54001bfff01000c207d74003081b5d0000007d746f0f3f701000cf07d440033c1d510000007d440053dff4f0006f5fcd5e725cbf347dcdc1fccc0025cbf347c1e71fccdf03707f33001f01fcccdc2387f335f8dc0fccc002d87f35370b01dcccdc2487d333708e17ccc005f83f34000b61bcd4dc2c05733000920fd09e753c7f34)))))
def bankCodeAt (i : Nat) := Routing.nthPacked 38 64 bankCode i
def headers (i : ℕ) : ℕ :=
  (if i < 30 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0xb710f19000f956ed8000b7000f9000f8000f810ef9000b7000d93aed8000b73aed8000b7000d9000d8000d8000b7000d8000d8000d7000d7000d7000d7000b8000b7000d7000b7000b70af3c00097 else (if i < 2 then 0xfa0011a000f9000fa000f9000f974ed8000b7000d97eed8000b7000f8000fa0011a000f9000d8000b774ed8000b70011a36ef9000b7000fa36ef9000b7000d90011a000f910ef9000b7000fa54ef9 else 0xf7000f8000f8000f8000d7000d8000b7000f8000f7000f7000d8000b7000d6000f716ef8000d72af3c000978373c0011b0011a0011a000f954ed8000f954ed8000f954ed80011a000f90011a0011a)) else (if i < 5 then (if i < 4 then 0xf8000d7000d9000d8000f8000f868ef8000d7000d8000b8000d8000d8000f7000d8000b7000b8000d7000b700097000b7000b7000d6000f9000f8000f8000d8000d7000f8000d8000f7000d600118 else 0xf8000d7000d8000d7000f8000d7000d8000d7000f9000f8000f8000d8000d7000f8000f8000d8000f7000d6000f8000f8000f7000f8000d8000f7000d7000b7000d6000d7000d7000d658d18000f8) else (if i < 6 then 0xd8000d8000d8000d7000b7000f9000d8000f8000d8000f8000d8000f8000f9000d866ed8000b7000d8000f9000d8000f8000d82eef8000d7000f8000d8000f8000d7000f9000f8000f868ef8000d7 else 0xf8000d8000d7000f8000f8000f8000d8000d7000d7000f7000f8000f8000d7000d8000b7000d6000f7000d9000d8000f8000d8000b8000d7000b7000d8000b7000d8000b7000b800097000f9000d8))) else (if i < 11 then (if i < 9 then (if i < 8 then 0xd7000f8000d8000f8000d8000d8000f8000f8000d9000f8000d8000f8000d8000b8000d7000d8000f8000b9000d8000d8000d8000d8000b8000d8000d8000d7000b7000d8000d7000f7000f9000f8 else 0xf9000f8000d8000f8000d8000f8000d8000f9000f8000f8000d8000d7000f8000f8000d8000f8000f9000f8000d8000d8000f9000f8000f8000d8000f8000d8000f8000d9000f8000d8000d8000b8) else (if i < 10 then 0xf9000d85aed8000b7000d8000f9000d8000d8000f9000f8000d8000f8000d9000f8000d8000d8000b8000d7000f8000d8000f8000d9000f8000f8000b9000d8000d8000d8000d7000b7000d8000d8 else 0xb7000d7000b7000d7000d7000d7000b76b33c000d9000d8000d8000b8000d8000b8000d8000b86d51c000da000f9000d9000f8000f8000d9000f8000f8000b9000d8000d8000d8000d8000f9000d8)) else (if i < 13 then (if i < 12 then 0xd8000d8000b8000d8000b7000b800097000d8000b7000d8000b77713c000b8000d7000b7000d7000b7000b700097000b7000d7000b72af3c000972d13c000b8000d7000b7000d7000d6000d7000d7 else 0xd7000d8000d7000b7000d7000b7000f8000f8000d9000b8000d8000b800097000d9000d8000b8000d8000d8000b7000d8000b8000b700097000d8000b7000d9000d8000b8000d8000b8000f8000d9) else (if i < 14 then 0xf8000d7000d7000d8000f7000f8000f7000f7000f8000d7000d8000f7000f8000f8000d8000f8000f7000f7000d6000f8000d8000b7000d6000f7000d6000d7000f8000d7000f8000f8000f8000d7 else 0xd8000d8000b8000d8000b8000d8000b86535c000f9000f8000f8000d8000f8000f8000f8000d8000f7000d6000f800118000f7000f8000f8000f8000d7000d7000d7000d8000b7000b7000f8000f7)))) else (if i < 22 then (if i < 18 then (if i < 16 then 0xd8000d7000f7000d7000b7000d6000d7000b7000d6000f820af700095000d7000d7000d8000b7000f7000d67115c000d8000b7000f7000e6000d6000c5000d712f7c000d7000b7000b75f33c000d9 else (if i < 17 then 0x20ad7000b7000d7000d7000d6000d620ad7000b722ab6000950009620af720ad700095000f8000f7000d7000d6000f7000d6000d6000f8000f7000d6000f7000f7000d7000d7000d6000d6000f7000d6 else 0xd6000d64aab600095000f7000d6000f7000d7000d6000d6000d6000d646af7000b50009546ad70009520af8000f820af7000d720ad700095000d7000d6000d6000d7000d6000b620af7000b5000d8)) else (if i < 20 then (if i < 19 then 0x20af70009548cf7000d620af7000f71eaf700095000f7000f720af7000f7000d7000d6000d6000d6000f7000d6000d6000f7000d6000d6000d7000d6000d6000d6000d6000d6000d6000d6000d6000d6 else 0x96000b6000b7000d7000b6000b7000b600096000d7000b7000b722cb70009622ad700095000f820af7000d7000d620cd80009620cd800096000f820af7000b5000f720af748cf7000d6000f7000f7) else (if i < 21 then 0xb7000b7000d7000b7000b7000d6000d7000b7000b722ad700095000d7000f8000d7000d8000d7000d7000d7000d7000b7000d7000d7000f7000d6000d8000b8000b7000b6000d6000d600097000b6 else 0xd8000d7000d7000b7000d6000d7000d7000d7000b7000d7000d7000d7000d7000d7000d7000d7000f7000d6000d8000d7000b7000d7000b8000d7000b7000d6000b7000d6000d7000b7000d7000b7))) else (if i < 26 then (if i < 24 then (if i < 23 then 0xd8000d8000d8000d7000f8000d7000d820ad7000b7000d7000b6000d6000d8000f7000f8000d7000d8000d8000f8000d8000d8000d720af8000d8000d720ad7000b7000b6000d7000d720ad7000f8 else 0xc5001191915c000d8000f73ef5c000b71915c000d8000d7000f74d33c000d9000f8000d8000f7000f7000d6000d820ad71ead720af7000b8000b7000b6000b7000b646ad700095000f8000d8000f8) else (if i < 25 then 0x11800118000f8000f7000f70011a000f9000f9000d80011a0011a00119000f90011a000f9000f9000d8000f9000d80011800107000f7000e6000f9000d800119000f8000f8000d7000f7000e6000d6 else 0x118000f7001190011800139001190011800139001180011900118000f7001180013900118001180011900119001190013900119001180011800119000f8000f800118000f7000f700119000f800119)) else (if i < 28 then (if i < 27 then 0x8ef9000b7000d97aed8000b762ed8000b714ef9000b7000d90cf1a000b77117c000f8000d7000d7000f7000d8000b7000f7000e6000d6000c5000d7000d8000b70af3c000978157c0013a0013900118 else 0xb7000b70011b0011a000fa0cef90011a000f9000fa52ef9000b70011a60ef9000b7000f97eed8000b710ef9000b7000f97eed8000b7000d6000fa0011a000f9000fa08ef9000d942ed842ed8000b7) else (if i < 29 then 0x10ef9000b7000fa54ef9000b710f19000f956ed8000b7000f9000f8000f810ef9000b7000d93aed8000b73aed8000b7000d9000d8000d8000b7000d8000d8000d7000d7000d7000d7000b8000b7000d7 else 0x11a000f90011a0011a000fa0011a000f9000fa000f9000f974ed8000b7000d97eed8000b7000f8000fa0011a000f9000d8000b774ed8000b70011a36ef9000b7000fa36ef9000b7000d90011a000f9))))) else (if i < 45 then (if i < 37 then (if i < 33 then (if i < 31 then 0x11a000fa0011a000fa0011a000f9000fa7b0f9000d80011a000f90011a000f9000fa000d9000d90011a000fa000d9000d9000b8000fa000d90011b0011a0011a000f954ed8000f954ed8000f954ed8 else (if i < 32 then 0x11a000f90013a30b390011932b1800095000f80011830b3936f19000d730b39000950011900118000f7001190011900119000f8000f8000f7000d60011a000f936ef9000b702d1a000960011b0011a else 0x96000f8000f7000f7000f7000d8000d7000d7000d7000f7000d6000d7000d6000d8000d7000d7000b7000d7000b8000b7000b7000d7000b7000d7000b7000b7000b7000d7000d6000d6000d6000d6)) else (if i < 35 then (if i < 34 then 0x36ef9000b7000fa000f936ef9000b734cf9000f9000f87ced8000b7000f8000d93aed8000b7000d6000f87ced8000b77ced8000b738cd800096000d9000d8000d8000d8000d7000d67aed8000b734cd8 else 0x78d18000f8000f7000f7000f7000f7000f7000d6000d7000d6000f7000d6000d6000d7000d6000d6000d6000d6000f7000d6000d7000d6000d6000d6000d60011900119000f800119000f8000f8000f7) else (if i < 36 then 0xf7000d6000f8000f7000f7000f7000d8000f7000d7000f7000f7000d7000d6000f7000f7000f8000d7000f7000f7000d8000f7000d7000f7000f7000d7000d6000d7000f7000b7000f77aed8000b7 else 0x953aed8000b700119000f834b390011934b18000f8000f7000d634b18000f91ad18000f80011800118000f8000f7000f7000d6000d6000f878d18000d634b18000b50009500095000f8000f7000f7))) else (if i < 41 then (if i < 39 then (if i < 38 then 0xd7000f93aed8000b7000d60013a001190011a000f900119000f8000f938cd8000960011a000f936f19000d7000b700119000f938b18000b50009500119000f8000f9000d8000f838b18000b500095 else 0xf930b19000f942ed8000b7000d630b180013a0011930d1a0009630d1a000960013a001190011900119000f80011a000f900119000f9000d80013a001190011a08f19000f9000f97aed8000b708f19) else (if i < 40 then 0xf7000f700118000f7000f8000f7000f7000f7000f70013a001190011a000f9001190011a00119000f9000f9000f8000d80011a00119000f9000f90011a10ef9000b70011a000f900119000f9000d8 else 0xd9000d874ed8000b7000d6000f8000d8000f874ed8000b774ed8000b71ced8000b732cd80009630cf90011930b1878d1830b186ed18000d630b18000f8000f700118000f7000f7000f8000f7000f7)) else (if i < 43 then (if i < 42 then 0x74ed8000b7000d6000f8000f8000f8000d9000d874ed8000b7000d6000f8000d8000f874ed8000b71ced8000b732cd800096000f9000f874ef8000d774ef8000d774ed8000b7000f81ced8000b7000f8 else 0x119000f9000d832b18000f9000f874ed8000b7000d630b1830b39000fa000f9000f900119000f9000f8000f7001196eef9000b76eef9000b71aef9000b7000f930af8000f830af8000f9000f8000f8) else (if i < 44 then 0x30b19000f9000f830b1800119000f8000f8000f9000f874ed8000b7000d6000d6000f8000d8000f732b1800119000f8000f8000f9000f8000d8000f7000f8000d8000f732b180009530b390011a000f9 else 0xb708ef9000b7000f9000d8000f9000d832cf904cf9000960011a08f19000d7000f9000f924d1a000960011a00119000f9000f830b1930b3a0011a30b19000f930af830b1800119000f9000f830b18)))) else (if i < 52 then (if i < 48 then (if i < 46 then 0x11a00119001190011972ef9000b700119000f9000d8000f9001190011a000fa000f9000d832b18000d9000f8000d8000d850cd80009604cd8000f900119000f8000f9000d80011972ef9000b772ef9 else (if i < 47 then 0xf9000d800119000f9000f90011972ef9000b7000f97ced8000b7000d6000f9000d97eed8000b7000d6000f8000d810ef9000b700119000f9000f926cf90009632b1900119000f832cf90011902cf9 else 0xd6001190011900119000f80011900119001190011900119000f9001190011900119000f9001190011a72ef9000b7000d6000fa000f9000f90011972ef9000b7000d60011972ef9000b7000d6000f9)) else (if i < 50 then (if i < 49 then 0xd60011936ef9000b736ef9000b734cf9000960ef1a000b706d1a000960013a0011a000f90011a0011a0011a0011a0011a0011a000f90013a0011a0011900119000f900119001190011972ef9000b7 else 0x11a0013a0011a0011a0011a000f9000f9001190013a001190011a000f900119000f80011a0013a72f19000d70011a0011a0011a000f94ecf9000960011a3ccf900096000fa3ccf90009640ef9000b7) else (if i < 51 then 0x139001180013900118001180011b000fa000fa000fa000d9000fa000d90cf1a000b7000fa000d90011b0011a50cf9000960011a52ef9000b7000fa000f9000f852ef9000b7000f950cf902cf90013a else 0xf8000f8000d7000d8000f800118000f7000f7000f8000f7000f8000d7000f7000f7000d8000d7000d7000d7000f7000d6000d7000d60013900118001180015a001390013900139001390013900139))) else (if i < 56 then (if i < 54 then (if i < 53 then 0x13a0011900119001190013a00139001190011800118000f7000f7000f7001390013900119000f8001190011a00119000f8000f8000f800119000f90011900119000f900119000f9000f8000f8000f9 else 0x1190013a0013a00119001190013a001390011a00119000f9000f9000f9000d80013a001190013a00119001190013900119001180013900139001190011a00119000f9000f9000f9001390011800118) else (if i < 55 then 0x14f19000d7001190013a00119001190013a00119001190011900119001190011a00119000f9000f90011910f19000d700119001390013a0013a00119001190011900119000f80013a72f19000d7000b7 else 0x119000f900119000f800119000f800119000f90011900119000f8000f800119000f9000f8000d800119000f8000f9000f8000f800139001180011800118000f7001180013a00119001190013a00119)) else (if i < 58 then (if i < 57 then 0x1190013a0011a000f900119000f9000f80013a00119001190013a0011a00119000f900119000f8000f8001190013a001190013a0013a001190013a0011900119001190013a001190011a0011900119 else 0x1190013a0013a001190013a0011a001190013a0013a0013a0013a0013a001190013a001190013a0011a001190013a0013a00119001190013a0013a001190013a0011a00119001190013a0011900119) else (if i < 59 then 0xf8000f8000d7000f8000d744f7c000d7000b7000b728f7c000d7000b7000b78375c0013b0013a0013a0011a0013a0013a0011a0013a001190011900119001190011a000f9000f9000f9000f90013a else 0x5d19c00118000f7000f7000f7000f7000d6000d6000f7000d6000f7000f7000d6000d6000f8))))))
def headersAt (i : Nat) := Routing.nthPacked 20 32 headers i
def shifts (i : ℕ) : ℕ :=
  (if i < 89 then (if i < 44 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x182c28040c8041a00010240c03118a81e09038040604080042018008040600040701e01 else 0x70000616038ec0803038081002000003c000500000011184402040082c0c0f020142800) else (if i < 3 then 0xe034000e048000a0301018080100000021a05010020006800000600800040f060486800 else (if i < 4 then 0x8100c00008084e16010100000060100601020044c360902c0000010180a00018000200 else 0x1000010700018060202002020302416000083400070f804000b018602605120340000))) else (if i < 8 then (if i < 6 then 0x2010000105860060c088201e020009c0027028040a000c0600a02098003009008080004 else (if i < 7 then 0x1044c006010203814028182c08050243803028140402000200e00040043600010040400 else 0x800c140400030080d000140006010040800000840200000043008000006e07008000000)) else (if i < 9 then 0x18080601000680002000043402020280005010180013000000a06000000c0115010040d else (if i < 10 then 0x300c140100000360003804000002800000105818020300808400601008001e000001a03 else 0x208c124a0004400000380c02140000c12010180c16030a8041a1b050280a030004c1402)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0x5803050140202000282000020040008040001612000040003018180207010000401 else 0x2b0080221000440606020080601000002a02050e40232008040001010001804028400a00) else (if i < 14 then 0x706e0b010140621000000008008140a00170000e01148000013008000007030900200 else (if i < 15 then 0x2800000401828221005004060100808020001818000a0081008170c8040004040801208 else 0xc040e068000006000000c030281c0802020581c0101004000004000080200800081c))) else (if i < 19 then (if i < 17 then 0x1c04040082000112401406090500016030082c0400000080e01038040803020000005 else (if i < 18 then 0x101430020e80400150102814390900002090002800230183c00000b80c0000000080030 else 0x850004a010041200128081c0f0380802000000c0409038041203018000e01000486e31)) else (if i < 20 then 0x4808000100804020c000080c00028686c01000480000010680008008280600128080c00 else (if i < 21 then 0x13808000a040ac01030180202000e0000903058220303858100c000100004028201400 else 0x404020401805008280427000081c04010104201008180601088080000040000c01))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0x18000800000f8164f078782231000504410050000000018040203040501804010283c00 else 0x8000e0001008000100010080204818020006808180f048141e01000400400000000206) else (if i < 25 then 0xc400a078080601030000600040002001000001c01050001005000600a04020000000 else (if i < 26 then 0x280400080102806070001c2c08010000c000300c32070200c0a0c0080c0e010405c080c else 0x1181c0401020280000040a41a03010000e000580016060001c3e12038100a03000141e00))) else (if i < 30 then (if i < 28 then 0x809c002b050300203090644008010140a02000006805008041e000e000000b01004000f else (if i < 29 then 0x80416090001e08090480a220003818060f8000001028082001018740a04178000a00 else 0x8042800000841e020080c00020380008101c01812030400c0002148580001030280260)) else (if i < 31 then 0x181800130002022010185c04030b8100200020109605190200e21000000202040941006 else (if i < 32 then 0x12014220100000000b0800c0200020080e04008880204018800c0e0200c4600000080200 else 0x10041200010000e00058240409010380802000004e040180c020f010500a01000200201)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0xe8cc040a0100414070400800000f82802041b8040e01078200022070900207070400600 else 0x182c020b0c0100c090500424050000406040088406060000c0403000000600020100807) else (if i < 36 then 0x880802000b0140201008141e0103060000109060040906018102b0c00014061684c020a else (if i < 37 then 0x1c080a090000409000341e0200010960400018260201030520a07000020c0100cbe00 else 0x281404081180c04031281062040003808000200c0002058000e000e0480e010082c0007))) else (if i < 41 then (if i < 39 then 0x48001401028000011060b00205000103e0002000000a0102c04000101400060001c000e else (if i < 40 then 0x4900002001a84420011a0000200110000008008040205058d03000008080801000201609 else 0x581420040400c06080b00c0a0c000780006080001a0f0781c0c000004024161c8444e20)) else (if i < 42 then 0x2082816001d80002140680c040b000044e03028082409018081402048083803080000400 else (if i < 43 then 0x806000400804000303000051800400010000018001303c1009000506e0a078080600 else 0x1c160109828200200020060f038282635030004c06028081202000040627030200007)))))) else (if i < 66 then (if i < 55 then (if i < 49 then (if i < 46 then (if i < 45 then 0x20080811000000006008284423000380c040681006000d0201804000000202000183607 else 0x380c3a1b0001c080d068041a00008280006050203a04008040215030000a05030140000) else (if i < 47 then 0x808020a028000a08010041402048040e1f020300e00000980c12090001400000140601 else (if i < 48 then 0x1104a040182c0c360001cbc11000045201050100a0005014041c0d810020a0a814082c else 0xb8300a000103002000001c1001000003610118182007008ac0429030000213000880401))) else (if i < 52 then (if i < 50 then 0x2002022020082c00001383c7c380080422090b84c0400068080c120308436010a0380201 else (if i < 51 then 0x495150000485050030001412010000c023f01000000d0280404030a0140001000000007 else 0x48480d040c40e3c078002a0b090b42e060d8140002078140a040000408170004c6e01)) else (if i < 53 then 0x40180c14010180c110a004220000008100206828040300818082d0e8a8001f0800c1603 else (if i < 54 then 0x486406040882c0001098000231058080603000203617040ac06290b0208402050000c00 else 0x81c38120b8300000000000400008540a01018083604000540804008080801008000010)))) else (if i < 60 then (if i < 57 then (if i < 56 then 0x2020281000191202418420381c460002070180407014002614000c4020006c085b else 0x8086200098000c0c0c8006000038640c012201c12000a8300202020082c07038080408) else (if i < 58 then 0x1f00c080b0100002030d00c00000100c0601068180601008080012000001005098000201 else (if i < 59 then 0x818182106004243b01004100102004001103800380c0c01000040381c0002018149812 else 0x30a90a0100000120002004000508040260b080000e08060c0520601008021f000000001))) else (if i < 63 then (if i < 61 then 0x488c0200000680209018000401310b42e01050540415170081c0e0000800040e8000202 else (if i < 62 then 0x80c00000302004190000026000003402022e8000003040001c0f0000074290002c0006 else 0xa00020000a11000002416038000c00060604c0012000000a04000083802800000a)) else (if i < 64 then 0x70100c030584840040180000051900c0c01090902c0a008000e0a010041206018386807 else (if i < 65 then 0x68601e010000c0408040500005100080c050e8580000560d40000000340e04018241401 else 0x10080a040019c00390f8040c00010c81617000580201008081814010340c1702000080a))))) else (if i < 77 then (if i < 71 then (if i < 68 then (if i < 67 then 0x1c1f0201c0e1800814021c0180c0007008083c020104c1804070301a44010181e27 else 0x20040001010701e0c018980228000280200078004422000080a0102018100907810160a) else (if i < 69 then 0x300032000300804010301004010a00c0200159380413010800807010082000068640405 else (if i < 70 then 0xb8f01803088040a00010000209060043a0005014024710034360930054740d078a86003 else 0x88001e000780404310786028110083c1a0003834000c0082802000800804000001c2204))) else (if i < 74 then (if i < 72 then 0x283008111001c5a1d01044080000831060217038020f048ec4a0003818020a080840007 else (if i < 73 then 0x4802570f0180200020ac08021900c0c310000c12030080402154280c00000f0702802 else 0x58001404128100e020304000001082c100100800080700008080601010000f02828020d)) else (if i < 75 then 0x986c0a22021480a0f0402c0a00008fc3a0006088340800810040b0700004070c0006e0f else (if i < 76 then 0xb84c2002008100002140103001000740400000041804118041008188402a0b010f00c00 else 0x2000360808068080607014100c02808100c0181c00020382c58230002c08060f8000403)))) else (if i < 83 then (if i < 80 then (if i < 78 then 0x10040a02009380e01010040e0b16810080030818022202018040101004181b000d4021a else (if i < 79 then 0x647c00000ac0e00000000c0a0b87002030105c2403048100218068080e18050bc0013 else 0x302400040000400010080c380a008140401008280a033a03c0620000901e120f8200408)) else (if i < 81 then 0x100404050000c20061f0000e2b0080808000981c1a020180800010000c30000000c0018 else (if i < 82 then 0x8100402058100200008088c090300828030b8000402011803c0114814140f1481c0203 else 0x80c2839018242219048381427010106216008003801028341a000300006011601c0007))) else (if i < 86 then (if i < 84 then 0x5a0000c1c10000281a900402806040081800000d86c0249008001c020b8540803 else (if i < 85 then 0x18047603028c00a0401818060201810323e010000223038301c64050081800020080815 else 0x98480c00080141c0c0084c080b020044a040a8240801018d03040008080000218340601)) else (if i < 87 then 0x8140005018000a000580c0804018ac98000b8501804048040a2c100300001068200432 else (if i < 88 then 0xf0040200008004447010041e02000180e330085808020580406000005c4205430002600 else 0x903c2a030106c000825004640a0195c000201004000620028a61d008880c020682c0000))))))) else (if i < 134 then (if i < 111 then (if i < 100 then (if i < 94 then (if i < 91 then (if i < 90 then 0x708c220d030704422060100e00008081c06001ec1e1d02014061f0103c0000010001601 else 0xb80c5402008280e000f83c041c020040e0e0007422000701c08027281c1e0038800b200) else (if i < 92 then 0xc280000074cd008000a230c1680014008301a0902014020200880002b01814000b else (if i < 93 then 0x103001250400013000000018010100405070fc04290082802011404c12000e0040205 else 0x8a07e398007690000080e021482c16470685c10020115440010081c02003f8bc3616))) else (if i < 97 then (if i < 95 then 0x700836090400c3014000000e5200000040b0d00820050180114000000c14002b0240a0f else (if i < 96 then 0x17088480a018000601009703e0b0f044040310800520a0300036000b00c362b008085801 else 0x48300a022a800061103824020404054022b03824c4040f80010ad050140a02010880e07)) else (if i < 98 then 0x4020a0680002040b80c0a060f808380903828000b010140410010300433050001c12 else (if i < 99 then 0x1504038110000c140100010000603000080300004200f068b046010a00004000004c0c01 else 0x5006480181ccc010b9782e02018b0024a0084026090007816051515048240b80c3e0b)))) else (if i < 105 then (if i < 102 then (if i < 101 then 0xf04c040100050402805054021c0b01024010091000040080076d00c80002000980c0a1f else 0x10a88800010180400000cc00000c80028070d0100205008d8020c350ac08090c84c0201) else (if i < 103 then 0x40812c160082c9e09090080e000b82002100000016000000000000f01000392f008001d else (if i < 104 then 0x430000802090041a410602800130382c00010f8240406008042400120001a8205818040a else 0x83e00020c6012780000200486c3200030180e011401408100a800122e018982a00))) else (if i < 108 then (if i < 106 then 0xc00404000f0341201188084402038140602040140c0000800240600090042b0000c2a14 else (if i < 107 then 0xf80402000d801160012018601003010000000004180108800de000d2187280058008003 else 0x8209c0600004001a02000000f0300412110400c08050000004010182c1401000280008)) else (if i < 109 then 0xb80002070300c1c01000001603168e83a1d068280a0000004260b06004282a000000000 else (if i < 110 then 0x10480007038e420230003c00110001804120000016020984400042e8801c00000001a04 else 0x6018084a03000101e0d0400d1c0220804040702820320c078001e00018000604))))) else (if i < 122 then (if i < 116 then (if i < 113 then (if i < 112 then 0x8804102e0b87848041080814020082d1c0400800180d0180c2413018703e00100100c1d else 0x60180000000183801010fc000c089785e0c010001e0a020040e02228083e17008180004) else (if i < 114 then 0x4a000087410000200c001d078000c020d80018001f80000100a80c04031f93c1201 else (if i < 115 then 0x684012040402802084a0004404030804400060b07e0e0022c5414008001465088100c02 else 0x800000601004081e1009404110303cb6030f014040400064000d05020300400024ba20))) else (if i < 119 then (if i < 117 then 0x50a81c030c9344a02028187e040089c040c048780013008000202050004401008580000 else (if i < 118 then 0x1814020e07800180e060b000000b0008c2e00800421a0100c0005018183e42000240000 else 0x100012000c02000330006010b50006426092184c0e0c0080000360d8080400088a40a0f)) else (if i < 120 then 0x3810c60000838540600004001c000045400008b82c09020143c023180c04140403c000a else (if i < 121 then 0x184c2a03020a00003000500200000480c08020080c01030000e02010040e02000081e01 else 0xf00c002b308f036080c80c02030104c041000800d00018004380001800d802030a0080e)))) else (if i < 128 then (if i < 125 then (if i < 123 then 0x40004071a43201070101a3d02000040000000003d03074be0011800000a0812c2608 else (if i < 124 then 0xf80c14030102c0a07000848a01188503611030181040058540410000e44600028d00604 else 0x1d000000301028000004874020014800000d1801400350105c10020680002000b8001615)) else (if i < 126 then 0x2818102b00000020205824060400068501d01170021e0c800000026000023d52820120f else (if i < 127 then 0x183004050285418210a99004880081c0013008080202000142206050000600008001a0a else 0xf824000e00020144a020540a3a060b8680001800342101030000c02088c22c138100c63))) else (if i < 131 then (if i < 129 then 0x110000a00020087c000182822190d0001a020000400170182032000181400d80b0001002 else (if i < 130 then 0x19989604168040a2a0100008000228c00010188c1202000180a0b0002c040e00008ae00 else 0x1c88c28710183400000902c020a00000aa030004c000005850242d048bc0c000205c0016)) else (if i < 132 then 0x800220009c1a18018502c030a80504050004c00180000c3e0412a0430140003c2614 else (if i < 133 then 0x685000bc19874488c0585446111201004040080c781e02804000d108848e06118000201 else 0x342a02020ac060f0483400090280804001f84c0218158902c0b00010180a01858620c)))))) else (if i < 156 then (if i < 145 then (if i < 139 then (if i < 136 then (if i < 135 then 0x40c00000204a4a0982000120606808112502c1606030a43207058001806660100203 else 0x210e40411240680a060480800070403c02090001c061a000142c0c0482c0e02330d04001) else (if i < 137 then 0x58200403028d0261b0200c200400010f80a090006c1e312fcb447070480012010142202 else (if i < 138 then 0x501c7c1e059ec78100000406270286046390306c02010300430010b81c1601008940207 else 0x3c00660000010090704448051b8bc1e00000482a0b120200e241112c0000010000000))) else (if i < 142 then (if i < 140 then 0x428500c4f020000000078000c0304048220500000040503804de01008343a1d028040000 else (if i < 141 then 0x2c9e02048e09e1f020004407000680034178045206038644808020dc86071080c0a47 else 0x12d4e090f80c42041b98c040005828000349830ee000701802232181c3a0a01814060c)) else (if i < 143 then 0x1838da0e32018a6221702c00220485c200b2a8040802048181200010502e082500c0403 else (if i < 144 then 0x586008090080c040203800c010170f42a002c8340c12208000e1b000083809071148600 else 0x30000002090e43a0d06000068101030002d010783604148580c0c11000003a0e068620a)))) else (if i < 150 then (if i < 147 then (if i < 146 then 0x3808000c0001002011c000050a820020e040504303050084000211080611a11187204 else 0x68005203008903e0c008707000008ed7a360184c22001601000170395c1e00058500a00) else (if i < 148 then 0x70185006048042cbf0183c04000280cc80e0d8c8080e05cd00040050480a00010140818 else (if i < 149 then 0x5060000200028de1e0a8200800010001613048cc1401010003c000000410000f0180006 else 0x1006000204c5a000514c129e0a07402070586406000180144060280c22000001c0804))) else (if i < 153 then (if i < 151 then 0x68200e0f1302408392a128521a3107c0c4a1901c00100080d183b0780818050f0040601 else (if i < 152 then 0x170140412018312c10008184c011607c0803000006c03000007003091481a000b0000827 else 0x6810b8061b04c261c00084080000028d0055c86c4a0005054000e0d0e42809020000200)) else (if i < 154 then 0x1e5908030200f0786c06001504020041881804070788c6a33468d80242000007419 else (if i < 155 then 0x8084021303860400d0a8c024020000c280006098020605804000f04049a40107000320e else 0xf80400160400878000100070210c80c02000b0000404018101233120482c061d11c185e))))) else (if i < 167 then (if i < 161 then (if i < 158 then (if i < 157 then 0x82381e000000004001705c160a0d87420000801400fb038080e0a078e4220d048044622 else 0x4004121312288004d0c084bc120384802010c11810451b0354800170289c1f120440808) else (if i < 159 then 0x2018020015064101e030200a610081880120f0380201000183c14118546628040240c00 else (if i < 160 then 0x178a0de0a058ec1c0008814123e018605c070880000271f048081a0207c0086088600220 else 0x280410e40701814250b1b412060000002041a8780c242f8640800008042e05030012201))) else (if i < 164 then (if i < 162 then 0x21340383409854043800000923a008e4061c1f83004110001800081280c9c21000300001 else (if i < 163 then 0x880448050009c4405080480e80138000000060000a47020008200090041a02360b00000 else 0xd000b40302008020008804300500834623a008181c040f8000002078744032000082400)) else (if i < 165 then 0x3b0581613002a4441d060103e0b00854aea3100040a8302000021a021040448048640004 else (if i < 166 then 0x1004089304014181504858120a0381000073783c5624030307616000a8a612010092403 else 0x7828202c0120820090000c86120000c1c6b1901c04010201c16720001439ae3d9900630)))) else (if i < 173 then (if i < 170 then (if i < 168 then 0xe0153c0d0807802040001060070000c400207d600208008040a000a89c0000188ac0a05 else (if i < 169 then 0x50181a06038d000280087c8a00000154a733901c9a2e08008ea561d000080902000280b else 0x19018000b0005c020304014000d130241c00148846601678001a110383004180881c0000)) else (if i < 171 then 0x805810090183c5e2a0383c8ebf1881c7403048207804228ac282527034120e05058cc01 else (if i < 172 then 0x30140c5c0b0006e740389472070586402000100008041a83000080403d8a00080841402 else 0x1000a2000902814730e070000b0081c062708b58401d010300c0100004061e0a0080e4f))) else (if i < 176 then (if i < 174 then 0x820ce6e3d8080ebf488112426028d408520619c08090081432284a970a61a080106e00 else (if i < 175 then 0x6800202e3d8e1f2a40e00408001e00432040c0e0000919800d803000d0007603008320e else 0x3800000000000040c180249a121d00810160384c00010381822680201c1eb3038143422)) else (if i < 177 then 0x604552310e00c3e43210f4440f00024142c1b8085a180003808030a9b058b0038103600 else (if i < 178 then 0x20160640504824020228068402a0180002050284c3e540480806060c8309815008000209 else 0x100b048641e120f81c2201130f40007))))))))
def shiftsAt (i : Nat) := Routing.nthPacked 9 32 shifts i
def slots (i : ℕ) : ℕ :=
  (if i < 300 then (if i < 150 then (if i < 75 then (if i < 37 then (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x4a00001920e645389dca61c8b1497340d414d8d5b008d921483a731a1cc00020073c9e0d4f495b8f60000f3d1974801e89136000 else 0x4e52f76462ae38e6a404f128695032220000a0f00022d9fd2a944af1e052aa7953c1cb6cf86f75000120560ca9c862a3740007a2) else (if i < 3 then 0xf4e6b13bdafc9056b7541d22297faa11407800107200053da891b687897a99dd1e9ef8f4662325d52a984c480250747e0 else 0x53cb1981dc86955ba4051107a89e84ade1bd2d282a20e6586a067be4decdca87545ba070ee88a617892e60227a25319f29a82789)) else (if i < 6 then (if i < 5 then 0x52ca0e42c27a1656be357e8b384d243b400130f40e1e69114789000000196c0000001eb9804a7845b3d78f5a26c40e0001b365df else 0x3d6a2602b083a3cf45a4f1332c7080000f628b7766ae41a267893fe9fc0f5a7d33c0a9d1b5480f89b2455d287e76651e89312872) else (if i < 7 then 0x4808731192a778128001986d3b41ca1a5198ba848080000000d756a851c0008734d2255d1764fb00000000008b783730e0f5a020 else (if i < 8 then 0x69c38a116e00056b80012a882105daa60954aeb0001f156568c91bf3b78000aa10002ff50548697f820e89c6d4d571a89040a81c else 0x507222260e985480b6f50560000000bf54e28be49b240447078100039c505682b4109dd1074bf251a2f8944825941d1fc0f4e783)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0x5fe89c000098976e0b09072de375a1eb40009506cda1cc000c963c0234c000aef44daac80000000001f9a2fa00080c3b85214000 else 0x3b99ef609e0003d69c612aaa248cc000201caa45e0037116ebe2440a0709808fb4441dd1a04da545b9eb520269a52f21cd17cf86) else (if i < 12 then 0x36c40000000002085fd000000000013933b94360000000b417be21a187289b3ddac412aaacf3f320e97e09013c4c3d539c7ad else 0x3248002706989643177838879e4500694900aa15baa2d984e00070600014480000002d8560c7f064b20e8f30872000000000086b)) else (if i < 15 then (if i < 14 then 0x2debbb16848b73fba66e44e7899f91e0d05676d5a4a27daf683a40e270d448d1d446a0ed3c6d536921e805268727fdbad5720855 else 0x3f033c1e689898a42404f072e34c423cda360004f6cc84f13011a00208114683a4852329110839727419931217f4392c606acc36) else (if i < 16 then 0x67f33ccee87a29392405514a264809eb51baa2d40e2ff5a568395832e88f7615f00009b51eeb2a63289ecee898949a9e0196e973 else (if i < 17 then 0x10e68693d6a1a51287743cba3310ba3433e84680f12bf400003656be8553d4298cf127a20000000f129a4296a405110903 else 0x4534cdd4228dd58aa0ad35e8f37dba1a0fa0a304102cf0000c4a63f8001c0cf526749dd00000000001e247ea8907110dcd202000))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 0x5f01e014e87a2458b274f5a82b708185c7b4c746ed3c51e3339a66b22412042c516e02b4f2e8d95629e25072901480a405174c90 else 0x44420e5e72a2494107d52028b1550a81a6212cd32db8cdc20b7a87b1eb5f628175afac20f12869479a1a516f0de3e2a3262805dd) else (if i < 21 then 0x503a0e4b34901705a0e994a85d42cb578f76839566baed16e7976e9b921072a247c91eb5b94989967a37504240553ca4d0f12cfe else 0x13cc8b17ea0f3121b7d507293359607b10a87ad376a1a51989c41379e255f102e0c784dd2fcb9e01726551b090128892355f67bb)) else (if i < 24 then (if i < 23 then 0x6a821a4fc47a64822cb94c60003c18000f120004802bbd0d289b00000000009894c4cc68000000000264400091f46c0954000000 else 0x8dfae2df1acc4000283cf02000a0e8000fee7ad4e8217512aec68d91dc90fc7898141f9a09ec150001e993129013d120adcbefba) else (if i < 25 then 0x480c769f0e8723d43695bb47ad6793c650720fe9d3255d7fb148000075172877400022dd1be78943421a11e482b480a2d9322bf2 else (if i < 26 then 0x41c936a2ae0004c4a0e4f2e77f3f83aa4f4400045ba2d8f12a08480a2e90e66f97681588f7281c3c0abacf5afaa839a10c83c6c3 else 0x7e7a0e5988a240002e658fe7eb4818b6c240d9d480c1e146e8dd51200011740004b240d80007ad4c4a404000c7b4c5c7c136eceb)))) else (if i < 32 then (if i < 29 then (if i < 28 then 0x2b19f88000cc445d2bbda5495741ca55d14d099459abbd394aa13d12e650d2000196a1f93c116e4f80001d0cfc265200002668f3 else 0x2e845168c647d8dc1312eec410a8194fcabf4dec7edd648ee3c42c4d82a0e840a4e313f883a0001dcc1268cc720a405b0080f) else (if i < 30 then 0x41ca0ac000b55399a0ad04a0005fca0e4f5b09266aabecf6e0003fba0e982a9833c490213baec53d0cd08f4200000023746b2000 else (if i < 31 then 0x412a6d86dea243b72a59056c548ae2fd11f8ec11618000000869000383210a64f85aae0082b15461f211265e0003c4aa8a13c773 else 0x6e7ad5516e9e31e7039a42687347dc971b1c7ad44425521cc9315afa7ddfb72af41ca2de148a7850339d5456e1a410a6f54b47d5))) else (if i < 34 then (if i < 33 then 0x44c3d3920282b832a725202000643a2d9feef324c4a6ce1d0a054e41e24fc0d2161bafa000098991c9290f927d44c7a2dd110797 else 0x45ba691202a0a4aaa21d0e29d300046e657082a3c21e8916d34a3ba2c68fc093b98ca220f50873961408d0d200065a9e24f067a2) else (if i < 35 then 0x82c38305fcbac15ba1a681eb5f5a2bc8c000afc45f2bbd0572c10cd3a3ceec7ad5b69fbd9150210002eed9889b5434a34e2347a2 else (if i < 36 then 0x3d11dcc7b8bf84a8473c5428695c4b56d44883953898bcf448b643f28912b88393c4a03d6e07973d6b76949ad73512320cf8ad6c else 0x4cb0a705147e065f2fd116e82b407a2dc95c84a5cab01c7fcc766ad21f13e317443413d8f12d9a85f2d7e02cda546da93e516f33)))))) else (if i < 56 then (if i < 46 then (if i < 41 then (if i < 39 then (if i < 38 then 0x3741dd1752b5f6cca22120318e6584664ee482b70c852e4672dc3c0aecdc34b1041ca2217f282b3c4b69168cd2846bab30f128cc else 0x3d32690f1280f4d228a916ec8f64620e49aec0f82c22de06883a3c49dd120281738b1fde776789598a5d8f5aef23d121c93eebef) else (if i < 40 then 0x4013cca49c2800779f1d0547897779e5d074b5f4c420e641abfd480b20d46a80305a203d0ca8be444cd211104f0472284204c99a else 0x6179eb56be84f8e321192aa46d45b3ada6650d83c4b64d1bac3e3c181f5a4c7838b046b14a683a48b850502e911546a2dde2e913)) else (if i < 43 then (if i < 42 then 0x10727a25afa19521400000000011a68723d1289116e7a20002174000dd345b80015ec78936333b96023574079fd0a270c7 else 0x21a4000c6900011f8f5a00041c8000fc0901846a3551a2b450001f15f8c7a14662ce9110872615b7e81b10940ec20acbaaf1a) else (if i < 44 then 0x469a5710390873c9a8416d00053ba1dd0ee6a2a3891eb400015351202780000d01742c140000003d1000109e82b0000001056d84 else (if i < 45 then 0x45b2a8400050a0003995110da343f2c78000000439b900f44000770a0ddc2e86893ab881b1e9573f82fe542af7e61f3974e12dd2 else 0x3c080015987e619200000010093d6abc50d2d272491f156260003b020e4000cf61f5c7e1240fb30002fe40008173f1a405f147c9)))) else (if i < 51 then (if i < 48 then (if i < 47 then 0x89eb8591eebfa15ca1a5202afa047a89d4bc7a23c4a93d072f9758eab6ce5a18d10dae78f02da44f89e013488390002e6502e817 else 0x44821a1c587a248da261fd692141d3d34fbc81b47da2527368ba4b480019eaded567ab6db889010004068000d6a42c21c8344888) else (if i < 49 then 0x11b80009cba1a0ee87c545b22ddf6889b45ba1cd658b0152797a12027ad000349c00091764aa365c081c14011e9cbaca2a else (if i < 50 then 0x4340001a3a86951f0264f448ee1e840d40001f048080010068810f542e16708735fca404000e566cd9dd0f5a85d000323c0006ab else 0x20285a40002fa51922c46fba2dd3aa7a25121e24f5a9573f0116dc3e77400028910d30363b909a997e0005ad20e800043d))) else (if i < 53 then (if i < 52 then 0x3fbafd14488887c72630f12bf55af9f80f5083146ba34d31282b407a6c4f8ab0c597408cf5b08a40bc6c48fa42047d81a159e616 else 0x1dd0f2e0004c49eb4f00799505a4040007890000d840012764aaa5515f89634e4a0e400081c4390000f12a3b3d122d969c76f) else (if i < 54 then 0x3d69984f120000000001bc2ec96f721b501eb2e458a0acf12bf4932a74c99ec763c49eb9da08693c4c0a5072a0765b2404f76000 else (if i < 55 then 0x480b5fd0e6ded615a3dcf5a8d3410aa010e421c652a0e40007890002a84f1282b4809f9c0008b30002070f4400040e38c1ac6839 else 0x59e4dc516e9897f821a5c409403c4a40e5aea075cf9eb5b748683f31e04f5ace13c0289107487900022d91f68c93d349a1d9682b))))) else (if i < 65 then (if i < 60 then (if i < 58 then (if i < 57 then 0x4cf152ea534809e24d669016c6323184ac2863ca26d5de95b3f821a62b2bfd7f79dcd51400041080000008b747dbcc80e523a else 0x3c01e050e46b00004eb0f120006152c0cee8bfd3f31ea516e8964809f6de1714f4d2203dcf27e030203f5c4e1573e4b845064f23) else (if i < 59 then 0x41cc12940c0003719f15038dac3f39e25110d7f68421c9e1e00000012e00008a695abc5e3a478900032604b486843948c0f1283d else 0x612281a2de1cf9ce21c90d20009b62fe4812ee04d21e2565890140e22d916c7d00000000f403606411e04f0684c0be222139c000)) else (if i < 62 then (if i < 61 then 0x53e0000f5aa243fba9c9392bf63d6b2480007ad3ba3e4dca0000550a6dc0012e845bc5c516c81c415ab15072985687a071073424 else 0x3c48000f5ad3800020e4000cb686f1eb40000003d6846134886961e8000fcc7833f30000000b103ba2a390cc00051224057fa5f4) else (if i < 63 then 0x3f8912945899651421a585eae304a27c1bb4da54d4c6f5d9690140e2a9d4482dd3a2800116e9b484580010d0d013ba0ad93e4000 else (if i < 64 then 0x1bc37f9452869423282927c5e652407c9bd25a5410acb516e3003e2b20d2147ad7434bf4f12a2445b2fd0f5a6182fc1770ee8e5f else 0x6f3800120299352a00004ceba790fa59d414000000327592c4eb97dcb9202083a0002d1931250d00000000009f101d05910e4964)))) else (if i < 70 then (if i < 67 then (if i < 66 then 0x807127d5427ad32e90f999ad3d1b8a1a1b5f0cc91c2f5d3229572cb22dcf2e7a244c331107c7814cb22dc00094041c9eb5b5cb23 else 0x49c31490728b941cb768ee4cc43d6a4051723484a62691f288dd4e521ca46e00017184e40007a23f020908c2b6e26ab274f127e9) else (if i < 68 then 0x962a2ed11105145bb8410d058d0002051a320008dd227937e9eb5feadc0fcc83941c9ea11bacc4480b1f5c200005b54265414789 else (if i < 69 then 0x3d11e24f02ceb95744b93ec7740de22d8838780708148d0d0890623223204a7bb659a2204950284c4a03dec338d051a428f3802d else 0x3e387910308693f4800000080f3e8a2f40000004079f6c000c963c49df0f129ca8e29e243ec9ca862c30e59b2953c4c4090d28b6))) else (if i < 72 then (if i < 71 then 0x55080018300003c48001e9c8394d9c42d1110ff4cea9d136c9017aca7496228726129e5e3f20003ba00011f094c4bfb46a1f24b3 else 0x71ea3b916e7a8434a405b4699272620e51027894444c691110eb24f12bd3e2d8e41cba40f1291a427800194c8b70002d7d2b8817) else (if i < 73 then 0x3d41dd116e81c3f3305441e8d322720e61141870000001e264e20003df0f127ad0001f800008b7940800173b01b77a3ce9aa4a63 else (if i < 74 then 0x68cc0b00e68cc550800107400045b0000f0282b3ba1fdcad93323d6a1a61a42b40002a1c0000004149efa5ca14d5f82c51268940 else 0x4e520ad073028641ad19d9288878d1dc890f1324fca62400111b41d4f9cf1277e3d120e90bb2a700027212de46241caf240000ed))))))) else (if i < 112 then (if i < 93 then (if i < 84 then (if i < 79 then (if i < 77 then (if i < 76 then 0x63695f0fc07ad3e513c92028b745f125d16e8b7439d01109478948b9dd00007e965344dd7588680001a8d4c80004e739a0f061b9 else 0x2b7cf160458f380010e47b94399f984108398ee4e852ec130439a6d80009bd45b3c08000fab48e000136c11154c23cc32a0ab) else (if i < 78 then 0x4809dcce00aa165bb4791147724342a557f2e9c719a855eda82b652272936d2a3a0b2968f92879415931dea60000001dd194a85d else 0x3ba313a82a8175fca40594aaa1000473a0108395f11eb5e94fbb00021cc836c9300035b90567a24f1cd79ffd087464cc4129d13a)) else (if i < 81 then (if i < 80 then 0x45b30954f29fd55c26d8b1083a4498aa624481c6621e8800081c4aa2690f12b104c4bb042f686941d42058507a160ac67ce32839 else 0x2ac8bd1ad925b425b215900b1468ea7d10d2bf00e126e541eb7b3c19584f44a2458ec56d00400000033113e6a714cbbef917e901) else (if i < 82 then 0x5e09e24108db53d420ac0000503d68a55c9cad145b95b42f4cc43cbc04d16c898415b6e8f203fb693a0e50ba0000002a25b32cd6 else (if i < 83 then 0x41ca3ec0000d6415c8d8ee89bd612a2de21e8883f03d523e2131572a0eda3ef5f5b840a10fcc396af2c4da367cf79c0001e4e869 else 0x434208534835b30900010287fc8391f8000088f4ab80010d2891612bc090067e0899800101ee173dd80016340003d1124206ada1)))) else (if i < 88 then (if i < 86 then (if i < 85 then 0x82da1c66c85bf45bcb4d9e681c23a3cd91287a848bc1c961a7ad5fa24100ba839791aa51f5ab2c45bad7c0007cb0004e492029a4 else 0x3d12b8c616ba831eb9010d29f548521c91f08947064ca93ae77411124050d28cc7ca98ad5207ad36c22ddee726164821cd8bc87e) else (if i < 87 then 0x4e84161be08a6906cc8cafa5583f8800102e78101ba739318f3171e8db191800041ca3dc00000000000014611843c4b3298fe8b6 else 0x4aa23d12a8cb6439a03cf447f73da08b4f1270e45bb571ba30bd40ba2dd3129cc677256cee89a461e9f80f128393ba4875659032)) else (if i < 90 then (if i < 89 then 0x5831dcd4f82ea5152174f12c506a324050731e53ba2e64f4e888516ac41ba6c6807a27c166e9ac3d0a561b308726468ab5bf88c8 else 0x41d3d25a5cf293d69e255f8e1337927295f2e625239f80f06bf54349f1583a7c37553405ae701241ca2701bcd615121f16590c9f) else (if i < 91 then 0x8332a1ddb6000000397d68cf69000240431d0ce2d9bc380000000003bcd3127a24699dd107280f4803bdcf12b915299e88f56bfd else (if i < 92 then 0x687c55d71a781496a3b4f12b6141c1e25d1498904280017087a23e280018d20006a829500008217c6b548000000742b768f0090a else 0x2d38001edc0009f321a0d4883a00025b61f6872437ab7d48a7e03d6a4110ba7a29711f80000000415bcd8000a230002221d5c8b7))))) else (if i < 102 then (if i < 97 then (if i < 95 then (if i < 94 then 0x1b19e880013094649fc158c62a51c02a4e067a65122ef0f8a8db000000158a0003ba1e8800043b0003f7000000047980012aa000 else 0x4f1cc7d072fb380a203e10e7c3459ab1916e83966ab405c989f10a280013e28394a9a34cce4773482477200290190a1dd18628b7) else (if i < 96 then 0x3468ee800045a1dd1042cc541d00027300000001dcceeac0b45430950e704b7b0a2dd8d67a276329d10bad9d3f023197f283a else 0x51220acf5b08d60ac44d0e47bb4399eb507282a439a8a52287a743913996031446842b8d8ab1ef66207a53427ad00000016be839)) else (if i < 99 then (if i < 98 then 0x1198000000000518a2d80009f751220ea4a47c854e1dd14147e65052690ee8e1b480bb100008393c0800127d0d300020e50367ad else 0x464a4054be7ad447b858b0e83a3dda404f44000480bfcd0ba00041cabac1ce01a4c435c90d0000415a8c93227a258600014bc821) else (if i < 100 then 0x6c7358195707900021a1f0024441d3d78f129bd415c8b6148e750003e61b7878941d2981152dc63d425511e68390002221072000 else (if i < 101 then 0x6a89eb50387ed00025710568393ba33c5306b774390000000bf40002220000aa1000000139c0003c480021ace2e40e00000008bc else 0x439b3693628565af8001620d34000291c000b7a000289175885d4c480011108174533af97420003dca89102ef2a4808000ee8c32)))) else (if i < 107 then (if i < 104 then (if i < 103 then 0x53a437c0008193e5308599a72a5962ed0f2e7244078439f320003d6800227a70641ca0e962800058535ccf5a799653a0e937082b else 0x23d0f12b5f3d68000f44db96922819cc88736fe1cb9538000459189107e9014f89ff1043350503a691162f713c0a221110082) else (if i < 105 then 0x80c2964ebc1ac3d321e8f5a901494ab2175c879434a0e58ec55067c186db4a8b78aa80011ee00041c800000008059980027aa81c else (if i < 106 then 0x4e50000f2e93d4aaa221620797689c6393fad8e8f9bc70f121a344b272946a00019e000228e7897ea8000f5a0006272891518781 else 0x45b22dd7aac831b3b03cf44ccd4a321a93907bb3d83469fd2b2c910349502e00045ba1c4c4ec76953aac96c290a3d3223d8a67e0))) else (if i < 109 then (if i < 108 then 0x3cd1e25e7e7553ba1f40eb8b773c487f5e1000045b4dd400133b000208432e7a25be4b9d1208725899a716200002010001aeed81 else 0xb1ac4dff8a634441fc5c4c9894c880fd0d2bf03f69e26226901439a9ed4a489b23d2c4d198d410dfa1a68107743dfa1a21e64d3) else (if i < 110 then 0x28f30b90d09544c42f1e10b2f841d47f558ab2e3ba1f8145ac0f5881eb571410f3c49e254a0989531bb95aca8b753e2175bf0a39 else (if i < 111 then 0x2e99de4f4480f3fba7c54ae86846205511e07ad6723e499a08215972cbca8295550322154068b6525b4ecee88394542ff1d6c8b7 else 0x44c9354e48393f32a58000789860a7f4f4ca2400032dd4e45c528710c994a789410a0ac3aa8c9431c7690e62d241ca1a16eec7f)))))) else (if i < 131 then (if i < 121 then (if i < 116 then (if i < 114 then (if i < 113 then 0x6c09eb59d683a7cea0700000008e5ca7400000000022e945919e00021a57fa44b72f255d05683a4cb1f813f277456320e8f8a989 else 0x3c4b9151ee8204109e88000ddd6a59dc944914c3d6800150aa3083ba66df9eaa146ba8e226a8a10002cdd110000575a1a4f12bdb) else (if i < 115 then 0x41cc8f188a9713d6a500f509814809f6d9949893bc0d75aeaaef40131ccf8eadb519a1a58acac545ba1a5aceb446d6abb1f76000 else 0x5678c8d46a87278e01d8f5a98947d9eed5dea193d12981776774503a184f030a87a6a2210d2aa2557c6610569b73d0b83d0727ad)) else (if i < 118 then (if i < 117 then 0x81a80011100005d89e98d9800067b80025b661941d206d4babf43d443d645c8693f335a8f448694c3a1c5a4e9da538b7adc17091 else 0x3c0bcd40d88694cb23b851295c434ca58a58e92417800144e7744440001b7c0005ef2561ba88b900022f573e81b6561f82088837) else (if i < 119 then 0x3ba26d90567a7415a0453e07804c49f2c00000000020e6702000265174979301c4c8ae640009e44803d950307723c49e790a8888 else (if i < 120 then 0x3e135cd1100000003398f76000409a5500008392cf262683e0005feb13952478100020e604ab2575b27c50d28786e425515609f1 else 0x318c000989434a1a99529013b935900009894852e8244c82b59d46dcf069330001e2546498800023394f287300000016907e6)))) else (if i < 126 then (if i < 123 then (if i < 122 then 0x2fe47fe8720003ae00010735a3c7b94488d3566bcd54e8efd46eb91918cd713ba406d0ba00045b0aacf1c0000000128000fd8 else 0x575a274e7619e3d6be49198b2e44a2464f507a2707b12c91c8b75d41e24f42bfd73840b51ed0214159dd0f12a5a6fe2d7d202000) else (if i < 124 then 0x5d68ca99207b33ba14813fa7727b4a4057aef5c89393810d3053407b3bdbfe93e4091dd0a9083951220e4000a0248228910e2000 else (if i < 125 then 0x52c240480ea1d35db8550e70cc480926d87c78900022d9542ab2652b20d2060e9415b2dc7b07741a0abbcf025ff415a6d5b5c901 else 0x60a9eb53fa87241cade910b377254a0e511c9894661e0d01e8884cb3e08f12d8d3d11dd0ee88dd4c4b944ee4df95919121074b1a))) else (if i < 128 then (if i < 127 then 0x3c4abbdebc7a85619f09e7c85d4aab1e085eda422cae44f12839444303cbe4d66564b3196be7bb44b150cf5a7894cb203cf02ddd else 0x7701eb40000000000000000c4e0000000bb04e13c011a0f4c78341c815117291f3c4a0a98d6a594809e04ee89ab4664e2932c788) else (if i < 129 then 0x79a9dd116e0009238f762731bf95d9f940006cf6c70001efe00000030f97aecfe4e8a26230000000039210d000073b2028000000 else (if i < 130 then 0x5ab0001036b3100000014488722751e04f120004699eb591ed26516a624f12aef434a438ee498953e1e242f124b840b45d2b6000 else 0x3dba2dc00083988d20e80009530b7aa84000ec85831e88f5a78947980010628b40000000000d029561b6da0ca3d4808001928869))))) else (if i < 140 then (if i < 135 then (if i < 133 then (if i < 132 then 0x287501e7894661dd10d87cc40e331101e996220a2c905a00000033c40000004f1a62000000068eb3452031ab8380519df8955 else 0x222189ca2451fbca50e48728faa2ee5c82b148248a24309014c2aed0e9282b416ac410ba67d749a40549a83945bc6290e4789) else (if i < 134 then 0x744b57a63a7a87c6a6f4f00bf93f5a1a4f0334d41c93111c482b415bd651e47894dd17e4f96f98415b6051a67a24662375faf294 else 0x1248001348d280002d31c1827d00020e90369024e721cd91879770824053127ad3c4a624f5a81c8c730e4f5a75b41d22d92a6cc4)) else (if i < 137 then (if i < 136 then 0x3d11eb5bcc7ad351281e70b1ba83c30e50e4b0453e27cd16e7a13ba23706b10c3415a1c99f28b751820e4fc0b572cc2dc2536901 else 0x53db5c50e477c0001eb4000a243ba22c568910f3c494c132cda49c141054581ca3c01eb565d2ef4152becf409bd41ca2d95f8774) else (if i < 138 then 0x7062d412ca8b6415b015072c963d4255110a0003f4c8c155c4a694aa1a23505716942635074cab84226dd52ced93d11fa80008b6 else (if i < 139 then 0x49eb0a191e8b6105a404ab67ad589abd4f5a7ad5c34edd416d4d4061e882e6d2046f9e056e0d7f64937f140e78987421a4d94985 else 0x3dc2d7cf5afff79ab7a06a8f28480b7050e68b73899e05042bf449a3ef9c988e17e3220655a8b74cb3db15f28b75afa1f98de9f2)))) else (if i < 145 then (if i < 142 then (if i < 141 then 0x6d22bd9fc20285c71e250752a93d6b69190657e480a0e59208d73c4834a78b427427a0bd16e940256b0e164c7e06348ac0fb6cf2 else 0x4bc8000f120003e49d119ac18597b80012801064aa236dbe2c280000000f069016bfc21d96d117797000000102b3c4a0e4af2f31) else (if i < 143 then 0x523255d2ae9034eea2dcf020000000000dfe4ba6cac75db7703e4100fb50728983cba2d0000846415aa7920319d86489f1c84000 else (if i < 144 then 0x3dda1cdb02ca94db2b7d16e88845ea1a52ae9c941cb4718d2c903bd04ca3027747a6b200f847803c4a9d12b80917342774f02adf else 0x407c97d4e6b014e4a2dd0fc820440206d16f3b0597b2d583b08469fa92a1773a17ee2a85228f005afc0156649913c4c4fdfb0ac6))) else (if i < 147 then (if i < 146 then 0x4f4a8d5d0cf363c4a65800088845b4fbd0747c545ba8d502e0004f8899120a78998f23ed49eaa1128c09111000047727f4f5ade4 else 0x20e4f0600041c8000f44c4000031acf007f79f5a1e51ae82b210b27511087300000010721b247700016e400043922dd4b6839) else (if i < 148 then 0x21a00009010002f0d1d478005d27f11b32b35cd8001cfc868889b948000fd043920e8f5a8a840e00000008f4109a90d522901 else (if i < 149 then 0x453a1c8188000000000136c8b66fe1e8936c7744109745ba71556b080e5f92774480a9e53490a24fa351e1c8a063c4adbd0e4e30 else 0x6a3ac40ee6ac568520815172c051224057f00006401a7a6da78900020e9169172000254d13134a59620e92ee7e08f58001350989)))))))) else (if i < 225 then (if i < 187 then (if i < 168 then (if i < 159 then (if i < 154 then (if i < 152 then (if i < 151 then 0x3d680014480000000001932d2858d2729168c673c4c048000b18a0732d91f70c35cc9e8a31a9015c5b3299b419c5121f997a2766 else 0x210945a00045400014c80003c19f80000bf4480b2254c10c7433268800000000022e90e68bd71e0001c7a87c11cb3f9110ba7) else (if i < 153 then 0x741a891214e0b58e00016352f241c80004e200042ea3cd0e7293742d0340009ca0002b34f12a06000349cf030ee4f8a1cc04e95c else 0x6e2a410f5082b3ba2c698ecd8d480a1a4b187834159b490567f03a32205168acb45ba0ad16cd025ef8674f12ea619f36d64d690a)) else (if i < 156 then (if i < 155 then 0x516a550f02789530a9217333943c48319d9083941ca175c5e7c79891eecee8ec35882ef54bef3612db1fd18ca246481050f12872 else 0x38a320d072bba3b921cc904945417b8dd008ba17bfadd8ee400073b86c2102b10612a3190d0e0c2c014313728218c2206d232fb8) else (if i < 157 then 0x4aa1b792a88737df2725038af4587a4040000003c090c00bcb0010c1e251e8b7259627391ba47745ba22053e8dd415b72175c888 else (if i < 158 then 0x4c4a24284283a18e9dd0f44c663e48316550845434bbe52aabfd5fc0000ee89894e8b82d204b5f3cba9c50e69820002cddd8e000 else 0x31e800000041d1e04f129e3611d015110b2c5d600f50727d000011e4f1200050322d934800043926248d27970000c10f42281)))) else (if i < 163 then (if i < 161 then (if i < 160 then 0x4ae1c040007890002891a048883ba23c07948735a00c190e63766a8a40d0e48b34a3801c000954473c6440008b700002dd1b08ac else 0x545a42000087245b0530f327f06e780009b8000469a2605c48b645b8000f8482b0002c41042ca13c4b0e5448eaa9a89eb5b1c000) else (if i < 162 then 0x415c35d0e4c986f8a60d6e28215f3b1d8fe08c941cb625b70e0c0001f5940a000199a03c000b2c41989811107ad5fea0864768d3 else 0x44524050e2c60618b20cf060009fa92c51908728619e8884835c25eadad44f1fd48080013487893d1260d58ce954c4814dbbacb6)) else (if i < 165 then (if i < 164 then 0x3d6800000000063b00020d82e14808000fcc9f156f29d10e4f7855ea62602f2fe7b4a40567abf030eac06790fa1726203cff8f93 else 0x393111086947b8000f128213d1223cf1200062e1dd18faa735e43cec25eb894390000f5a996943800000082118a9e640008ac) else (if i < 166 then 0x898ae41dea7ad4773e4c3ca8883c4a65c00098968520e40008b65882b40f127998d63d5d10515562e1eb51b818245b21c98508a8 else (if i < 167 then 0x69122dc2ea7992809f1516e5526ff000162077436b22ddc762523d68471562d073f92428c3400044528dd918d0145ba22116f40a else 0x4c4a0e400078141cbb08f5aa076de26914e27ad85e8000b627697dba2da5dc83f53113b16f28cc3d434b0fee00000016dcf12aea))))) else (if i < 177 then (if i < 172 then (if i < 170 then (if i < 169 then 0x84e4631312b8b5fbb20d02edce5fa21c9fb69554d22c085e0f886b5a479bfe45d48243bd16cadf56333c111c85d41cb46db1eb46 else 0x4800cd9902ac59e6a0e451ace14394354f12839415a60d8fc9a479b21a537a6e45bab561aa2a353d0b411658b24434ada0912954) else (if i < 171 then 0x3d6a0e5bb27a25aea2d11e6f234cb1eb5cd527d41f4164f128886ae203d64f35a4340158f126643f01dd1e82a744c4a0710d29d8 else 0x54d9e857fb11d41d2b1951e2d145bbf84ee83520003e18f204404349eb5394ea67323d75542f299ff461929275a000206c0008b7)) else (if i < 174 then (if i < 173 then 0x8084a190d3253680a1cd906901479a1c5414b7061f0b900aa901814396c000f810002c400010b647daa94f948bd47700990d13e4 else 0x5feaa1d312c2d3b99f6e262d1c42ea0e901ec7b3cf2a60a06b3e59d16d581f32e4159eb4c902a64bd9eb532c7ad43499e22d0a24) else (if i < 175 then 0x4808c78f507e00000001e8e0005961d35376000914adc13f07744dba3759648961203be10d4cec40bbf380007ad42dc5598ec8ba else (if i < 176 then 0x8a9472aab915c030f1a0003052de10727a243904ade948fb2a0223cee878343421a45bf02b9050002432df01b42e40ffe000 else 0x7c600012b40003e28000000000553000056a0006e9a81c0000004c4a2280001b772643e40000003d68000000eca000060e796789)))) else (if i < 182 then (if i < 179 then (if i < 178 then 0x40e1e25136aa133420e89b000000000021968f345e800125682b1f98000000ce1434a40400000061e2204f0286b7b8c5b9072781 else 0x640bdbcf5a7893c49f14fc07745afa404f5a7bb4342174b747a23ba3e993488aa407a221ea490143da5d610aa6345a075d348780) else (if i < 180 then 0x5a323ed13082b068bc157c6ce23ba2404d28d9240e234d6504525b9459cf449e645b1e29074c7d00028fde707a13c48001818fe5 else (if i < 181 then 0x3a400013c69f740e22dd208b5d415a4040007ad0002f8c33600056044d0f447ad6059eb4f447746ca234c0000005a20001202770 else 0x6709140002a55f90000f1325e993a1a11751462cbc4d5f570ca46bc484000d3146eb435f3c7ad39bc50501e90172da0e816cc81))) else (if i < 184 then (if i < 183 then 0x424a0ad4b49b10000000000ac56ab800216cdb84159e0d1747994344d4cf50d505dba66d5431ff0000001acf15b479b775cc905c else 0x680ab850e72d13f3a1cc0007894514169c2077446ea3ec00081c00032599428b63d128e1662f19550a2ec0007f03fe337d3e27c3) else (if i < 185 then 0x3ed800191e7c56271e24fee80241c9df5312ca54d22404f5a9b741ca22107245f35534a17e8e7b538a6d9b22d7166a2cba0c8901 else (if i < 186 then 0x583260d17698971e1eecf127ad641ad29b7ca0f3d31fd83fc894080a0e60f47ad41ca0bc0009cf50821a5bdc8563429da96e07cf else 0x2c242090e4a074961f54f448733c4a1a50567cf4c4b9614487836132c54f447ad88d215988689b41ca89d038731427cc4dd548b6)))))) else (if i < 206 then (if i < 196 then (if i < 191 then (if i < 189 then (if i < 188 then 0x5629f9a27296e2849c11094cef469a1a4f46b2e41cb6e0ee67a279bb2d5b6a344415bec905700b4f7abf10f6b1e1299d0d056bfd else 0x66d08910d293e4159edd40c7a240da2d9202839434c8721f90e745b1dc965878992229e50728933d0a1a516e7ad5973d69698ccd) else (if i < 190 then 0x27722dc27ef9183a42c0f44d8141cc02507283a3d69e8907298c480a2dd3121d28b944f0f5abbf9da20e50e6b445d9c95d0e6b06 else 0x6bf9d493087893f8289d39ca10513a0e5404a9d00032d97428db46e800111102d3d6b6951688cc64426920c4d974aa1ff0000ca6)) else (if i < 193 then (if i < 192 then 0x9bca5793c7339418a0ae15d00400022d19b07a87ab1e25e18a2462d1a116b72610b922d1056bfd415ba1c9b6000434a404a8a888 else 0x3ba1e05bb51a300021a5074d813d09cf55c686a469a251006955439ab8cf128f441ca2dd394adf43220ad01eab59203b2100c8b7) else (if i < 194 then 0x4abbd497d4797895a0acf133004e708512027a20000000f5ad8a5881e2516e0004391b209f2e6945ba404f028ba43935fd326783 else (if i < 195 then 0x41d365a4e709e7e33439988c47000000005e78900025c92c4e6a4d24964fee9926a1000111058353a0b6144904552ab055a8c000 else 0x58e78944422d17f864c3c4bc60f4c0123cba634f5a7bb85f9eb5166af74d21e8944e0005f5272e6e521577c23cd9c6d42)))) else (if i < 201 then (if i < 198 then (if i < 197 then 0x59221a504221d3f01dd10d2b8e3c4a0e40009bd3c1a2cdcec0480711f28f5ad73673b3613909333ba25ac00082b3d68001448dcf else 0x44c1ea0f6e000410b76a71ebb04aea6d90d07ec591a4059909023d12c690d0b7e60324040007cc4390001f2ed8e3d1474e62a915) else (if i < 199 then 0x2fa875a6be7a274e8001edc81445e9eed3e48b73d139a195c9fd42434391e682a6d4a0851a60003c4b58d2ea00045bc88d69e7c5 else (if i < 200 then 0x91fc6115428733ba03ed5eccf141cae91072ace6a69a059c521a42a20e63388dd3ba1e5d6f68683e2b5cd2029016c450413126c0 else 0x6271e9516e6555989e8a0e4869439baf505a9513f029a639d1774aaa22116865407617bdeea8b74329ca51bac854809e250d912f))) else (if i < 203 then (if i < 202 then 0x8df1e250387b93f328e51108393e53585a508395a220e5056bcf1072a98b968734c49e256e0bf96761eb57b516c45bacb81b4e3c else 0x5719eb50569f93c1a76105729840e240526918e480a0e5042ce3597208000083a20c1c9db280006c71e98f131945412690f02904) else (if i < 204 then 0x80b30dd7e2b2c53da7d000090143933e1f168396499c2d65e7a261ea0e4f12b9937bc7066e910086320e50572168bc313d072ecc else (if i < 205 then 0x768402934883670426f52b6a7d0001eb4f128847cba0e5c8c8737722d196bf12445620e5b4898964c3dbc5967b83c0a53532cb6b else 0x4ab80012029b61f8af8e4111695feb5b16bef9800000010e488843623750d23d727e9ee124e7a6617a0e5c288e52563695b6c000))))) else (if i < 215 then (if i < 210 then (if i < 208 then (if i < 207 then 0x1b15072bfd3ba21f91728884089e997e888843f8fa511014000020ad5927d851f80710d09ee3e29f461ccb31000203c000263 else 0x4c1b884f5a86a51227c5eb097c5123218f32d513a04edd0ce8007ef180ddd07743d6a070fee08c512413d992b7085b0000f02798) else (if i < 209 then 0x430b19a14e77400022612aaa714d2000029094245ab9c27e73f02a623609320006ed00014b286179080023540000003694000dcf else 0x52a9e89280db759da890f2a8983d126250e4092319a0e8f440004341eb52628bb4442625bc40006d3400826b3085121ee5b74a61)) else (if i < 212 then (if i < 211 then 0x3f0000155c9ef01b22600001ef40b9ea1c6042551500010d000003100000000005882ae82d50fe3cc206d302a243d12d7e32ecba else 0x59607dd16e9a45a21e051307747532b7e2787745432890f4490179fc60546a3026c32a84000d277729eb52027743c4bf816748b0) else (if i < 213 then 0x84ea220f500007639dd1074a3500035357aea414440dac000d15435a3cd0567893d6a2e409677441d2b1a376b5f41ca0e8f14839 else (if i < 214 then 0x469b0f9d367213edb10907289900021a17be7ad00023ed1e0b2c00028d4f12000036aff520329e3d69eb504282b531b6acee87c5 else 0x41d1eb4f2f33245bafa9202f6b5d69dd01ee5c03fba58126e83a40da65916c9b744c27e91ae86941ca2dd072dba3ba3095dd47a2)))) else (if i < 220 then (if i < 217 then (if i < 216 then 0x53a2d7d7bb3d35cca3ed65890a75ba60cee8fa64390841c2d0a37aab0f991eb99717a3ecf5ae7f4253db91ba9013c4a625074dda else 0x3ba2904f1282b4aa1e25110b694853e78fc0ed66481320daa01741d25018853bd59f9fc13127812fbb79187c7e612420854e882f) else (if i < 218 then 0x479bc9168e7a211e21a47f07f73f4893567e7890d329ed0688f94c4127187c82b64836f11a69f196fa2ddb568885fcb75d5ec7f2 else (if i < 219 then 0x5631e51f36ec63c4b852372aa17892244f44d487764eb52be8f0444421979c8396b1baf103903d87332422af0933e4a05255ccfb else 0x4e49e24f128394444ba93948393cbb665c3f1da604a3dc59cf9e41caff52087ad434a5013e49015dc32617f0c08748a221a72772))) else (if i < 222 then (if i < 221 then 0x41d32d56207a2407800136e8683dd9eec63600061cabbcf0690176520e4f5aaa157fb509adae6d5cc9e252148693c01de516f25a else 0x76321a507502a44da221896808798260a83c8986a222211e67f770d4aa00008b62da08065d88734342e594b2872480b470f8c839) else (if i < 223 then 0x5459fa40010d8000000217a0000001ee520200093d2220ee6c48580c095448bf4883ca7d16ec4f4fb9e79110000157a0ada6c839 else (if i < 224 then 0x69ab6c1dd6be24440a6d29677467621a67700005a713365e24507da1825d5633d9b3ca1ca42aa157731ed6887890002690f38d17 else 0x5833c2400037d45bad69034c92322b3c8a7200000020e8f027832168001abcb684fb9e5db90b3a6bf8000d6abfd00026ad73d15e))))))) else (if i < 262 then (if i < 243 then (if i < 234 then (if i < 229 then (if i < 227 then (if i < 226 then 0x439bd1501eb443c4ab3088ca9376509d8f440a43eda31a63000086c240572283948e9e255bec9040c9e24000000000379c000000 else 0x4483ae605618c3d6a0650740c80000fa0fc00007ee20e50e2a7a7a0478615e8726e99dc9202000449a2dd1287ca49a20e516e80f) else (if i < 228 then 0x815a6f50e4d8e5081f81056a9d480a1c800000076400017fa8736481eb40008fb3c09ea163000048098f80000003d6b2a52030bf else 0x2e7dea68649743f3a6288720002335732a24344a0e5602b616330001afe00000020ac000c113d6a20c0011a100047500008d9)) else (if i < 231 then (if i < 230 then 0x4e03f4516c7626051dd0550a066a8313c67085d3c49eb50e4901685944920218642dc699b868735971e5d0d081c458b0e50d4000 else 0x4e8241d038b620001555bba90162a9e2516c8d380a3fd50d91e0063aff53a47ad47831f10867ed157103a188ce3117272917a82b) else (if i < 232 then 0x4c4b63cca6d7f41c94ed89cc7d63335cdbfe83a5b705ae1740003fba34d072789469a1a5062e5c479a8b4f02b108063139348000 else (if i < 233 then 0x8e629ec628839326904d16c869186a0e92fc8275feb2bc0007e06ec872d7facc46c920e9072e2d86a3e98df623d4fea3dc31126c else 0x3d124062da8883ba1e25ae278941f33118f611753e2ffcf069654db9f94f448c67b82cb905eac5479847598861e3eab2d181c5c9)))) else (if i < 238 then (if i < 236 then (if i < 235 then 0x3f69e8958adf03ccb3101ec9705569e0516d17f5c93c65a028687ba2ff66d701865421750baaa1562a2c65b27bb49f1f8da3a8d7 else 0x5c82f94f4605241cb298ee6fb04f03cb18729ad46c00ed48a90141c87e4f6edfd5989fde5d31e941c90a0ee678954faac167483a) else (if i < 237 then 0x3d3aac5060e645e024054dc8d75509214a287895192b190e67bb5832c410392aa3e2a0115521e64809eb60731252c72658f12d1d else 0x415a265bc4c8f3d6c5ad202e0366229c62aa90111622d10048724809e8a6de797597222166f1c943921a160ccbd5d6a0f192c789)) else (if i < 240 then (if i < 239 then 0x85e20e8f8a81e4ae20856b07972a34c9a0ad125480800139a0004d800017fa7bb0002375202f984a8a784018d4a5f7100d072809 else 0x1e9800082b8619fed1b27a23a61e24f5a77445b21a173cc287699e0d13093c54f0001202f59401800116c9dd0004a0d52c8f7) else (if i < 241 then 0x6dfafe5bdc99600020bd1746ea3ba00002165565fa21ca4b8e3f44fc490fcc90147d941c0003e45679f8107483951db308000e0e else (if i < 242 then 0x4c1b020ee800043996b5906b706df22211012604820000000a12440946c000c683fea2d99f137653c9e05206ac766eb1a0f845f0 else 0x41ca23dcd87a198c84110ba90a46ea1a5f892ac61f9c967567a26b5a1a1072b9991aa0acfbaf3a63d9e2517455c99484e1ed68b6))))) else (if i < 252 then (if i < 247 then (if i < 245 then (if i < 244 then 0x52628980007893f82d8165ca350ad8000874000434a9f00000b159722ddce2a2a00021a177c8146fa22215cc86861424f8f5a774 else 0x59aca3104337c4b200010e47fa0001a2c000000000203cfee20703da0e90720000002725557277279a1c90568b643400016f6901) else (if i < 246 then 0x4d7b0e5f948c60a51e053de8b73c59cc26c48985afa0861cc9016101a281847734dea260000ad4740a690f129894c89781982c15 else 0x2baa2b9072b2c3273ae9be295565b21cd55ea248c2b49d54307e569af344d680f1371e88ffc7a2609a37501f022434ad7d4b8774)) else (if i < 249 then (if i < 248 then 0x8753684f9e8394d14a9e04a8b6417ada1c40781506a0adeca9b940e1eb5072a355a99a98000a243d1b47999ae003ba49a9d1e8c9 else 0x5fc7c516e54f91da0e97f2772410a1a58f61da53a2260b64f2e29fa0bd60c8695aea4f92b6781807b095a130bb91f2f8dca8901) else (if i < 250 then 0x3ba20e90d298354ab339cc0de95b420e9542d8d3ba333d110f1945b3e11ea8b2e7ab1ab1348d123d128d5200e0965a81fd2a8c8b else (if i < 251 then 0x8809e256069a44fea0bd5c68b750328911bad0d4349e2519735245ca4f9d087263c01eb538cbfd4393d08030bf4479ac2d36c81c else 0xf69dd132ccc49d4cd82540c253c4a1ca0cb05858f9e89772d199481e88fd090a72a421116eca547d0cecfee0f88a41dc90e497e)))) else (if i < 257 then (if i < 254 then (if i < 253 then 0x6c7040e1443f668ea7f142c8c65d627f989c98940ba7f50d8b985b8285cee87809019e25e168985fa28a8f12c5c45ba9e1a9ee88 else 0x3ba22ddab0c2114f21c91f6b8e60508bd0e69893ba1e253c6a713cfa7f5a3ca9840ba1a516ed473c4c6e8fab1fa6eca5352aa431) else (if i < 255 then 0x305acb0f448883ddbe78f42917841c9b50748173d42b1a74a8207f2263116c9023dba4f901e8be4ae255046278951ea81e5127ad else (if i < 256 then 0x3ba2d7c8c67a33c4aa850727ad77a9e25110cb56771f0d84ac7645bc5e85ec65265323ed40e8ff9d41edd07277464821a5448e02 else 0x3c1c5e116f3017f1cf0520210c3ba1ea1d7e0161432cb9d0cd6545bb8f50721fc550a0e520315241cafed920fb7026a1a53129bd))) else (if i < 259 then (if i < 258 then 0x4fb9e89ba48dd434a1c94490664ea1eb5838e706dac088ee81bb562ab18e0abfd2d72b6d02e8980153e5cf5a8b4125a406744a24 else 0x3f72404f5a8694079f811b4c83410bd0d7e2d7d6b72b14f12e5c469c6490564ed64c1e25168b05439235cf5a8173a72625202fb2) else (if i < 260 then 0x72500011151ee41da3954489400000001e5c83d45b2444fca87345b21a1dc67d041d38e54640005124c75542ea6413a34da8a774 else (if i < 261 then 0x439a1c902c90158b405c0007c5880841c0000001511f98000c0852a2404f6e78746eab7c000a164ada1ccfced1a8531fc0f02000 else 0x30edd94fd03d41f512448b10000001448751000383105600087ca1c80fc8683eda404000d083c08b96258b3c86e31ad16c774)))))) else (if i < 281 then (if i < 271 then (if i < 266 then (if i < 264 then (if i < 263 then 0x17fa550db48b336e201973278300000000008b75af226166e0004399ff1110d5e8cd800116e8b76d29f15b1070a81b800162079e else 0x5d23509e4a00071e2084b952987dea405166cbf439a111448a244441e242548724152cb8000a353dda2e652483a7a6000165cc6c) else (if i < 265 then 0x880016e87ad5320c800007a25190a11b48000000320da7477441d1e0d05690140d8108faa9010002dc0000872577c0650e483a else 0x3da8000f7600076fa4062080777de268000082a6a8a15916c7a24eb43f80008734850001202a103d6af50fa083946eae8c00104f)) else (if i < 268 then (if i < 267 then 0x64cab9d040dda47dabd91107f03d42e652020003c01e25312000000000000000085aa0864608690001e5e25a00000000000008d7 else 0x45ec799628b6d65e2ae41b735f477aba50dc6673cca8490744715eb9dc8f84901011bc8a0d91ed434226d348d9b4ee26ddba6884) else (if i < 269 then 0x5391f80f12a327c98f84ee688e3aca1b8a687a142a20e527d181498a40ce0ec8c9819dd1348c6943f397630889453a03e8c94a75 else (if i < 270 then 0x4c480015a00000004de1062de117da8900010f45c4a624f5ab3172a800000083a810bdbcf3200071f40ed39800080a260d2f2989 else 0x2dca1a64271c14fa4845420c7b3b93d4d634d613c49eb493132d1851e2599287311ab86dc609b63f01a1d072000539b0a118c000)))) else (if i < 276 then (if i < 273 then (if i < 272 then 0x7f52ac8ef878841cb1180008f0647262400082b00025b80d486954f1eb4f008ba67f40c4000b0300000016be8a041ca64400109f else 0x3f01e89202a5e43593fcf026024fc9dd16f49a44851f14f123fd8c821a4f5b26641baec9038000337b534000dd38fe800215885d) else (if i < 274 then 0x3f01e254f2ac343925550d2d8f48f1fa5bb26b4434c621c3b1cc5ba810d448c2b43922d890cb254a591451807ad12f1e86452868 else (if i < 275 then 0x31d21c800000000019a9da40000001eb4f580005d6bcdded31533d722202ccc1a302a4292023263c18001f9e8397059e257f2b75 else 0x4348000062bf44342552050ab75809e2558c85e0001f9d83400056780017fa000000038d16f15c0004bd40c8821434b0f932e000))) else (if i < 278 then (if i < 277 then 0x3c1b20d3ee83a58832dd98e0000002bda774a424392b590e4b103e2c37a34a12132e445920290100000022900001a32169d90ba2 else 0x4798000f8a0007db00024a8d087c40001c5e7ad00020adb2edf26b9b8c1c60f5666c0001f6487e4808b99004000434a221320aa1) else (if i < 279 then 0x5fa4d091e6adf3ba2f2d2027a26419df084c7803c49e5c000eff2fb1e25ed27ad000000122e000000000000000000025540011d9 else (if i < 280 then 0x82a8ccfccf4b48200012150de827a1cd0ba0004ffa1c90568b93e7c59d46856772ab23cee89c816825521ca87200022e590aaa1 else 0x20e5ce0ca5415b5ee7af2293f02ce00008690003ee90e68d36c0a554000b1200022dd7510930001f8039a65741cb0b117a873))))) else (if i < 290 then (if i < 285 then (if i < 283 then (if i < 282 then 0x6290f9c0008730002a617f20000000000ba87890003d5e79295420822dd2a91008b720e58ec8fb7adaa84000afb4104379720000 else 0x47d800175a83a00000020509d04af2c414300000f3800160c8fb3d42d100007bb8a300010387b20003768000000000000132e000) else (if i < 284 then 0x4c4800107288b000000000087205280000000005a200000006fe0001eedb90772538bff4ee800085c80025486734d2471dc20000 else 0x5c81eb654281c07abee0c70bf93d14244f230f0447281e30afec439a0ea0507816f20001b9e9010000001b480000001e259e27c7)) else (if i < 287 then (if i < 286 then 0x47dc89505678146eca109400003c4a22117b0a53d322dcee47d09ba20ad0388684c4b4bc00105740e2220ee8a244c1acb0f50b2e else 0x51c80007de83a0001e5e03b0d1072a6dd59edcf41ca658fc089a5ae8001a5a4040004c897d8d63439323d1687d05194919bde989) else (if i < 288 then 0x16f27c55d869369caa2e34c90a3d22bbd0e540344b3990b5e7bb434ad7e75a8d33d12c5df38adf3c49e885768988171e26000799 else (if i < 289 then 0x771254132800024500005da5c853c8000f5acf30000001d92eeb4ab00000009014bd97b1c18c2782fac4c0009965c100012f47a2 else 0x9c3b4411a67f04ada1d5354afb6451e240000001472555e32000223a241648f723f8243cac00003dc1d2991adeb4348000aca000)))) else (if i < 295 then (if i < 292 then (if i < 291 then 0x5fe8001e9ac83115b83c0000000000000000ca53fbad7d65c000000235c0006360002b142fa8b758d464dba478028c20e40007ad else 0x3c4a00cb3a0000003dc1956d5e61c800107293f427a0e536e9180000995fd2fe83c19dd00000004cb21a468eb2e0001f9da3a000) else (if i < 293 then 0x4d21e240011950002d7c000aa541c8001c90c983d6ad7ce340004398000faabfd45a1eed60c0008501eb5d5a0f24fba0091a6a27 else (if i < 294 then 0x415cbacee8d874079f98c10f2e47da2b5de6a2a902a0e1f02b5d570000126800057580000000000002bbc0000006b9a405312000 else 0x3ba35400007ad8da0001056b2e45b00012aa83a7d61eb4f700003b923d4f120006f39e255de0005191dd0ee88be7b51e0c8b5096))) else (if i < 297 then (if i < 296 then 0x3109b1107218a44c106596a86971f9e04000b313d6ba285ea7730002b31f0e868000284573f1e34d0b554f127892631de1df4a53 else 0x3dbab8cd1efc89e54101620b373d6c7c90a80003f3a1cc0e08736ab2740f5ace24a00d9194e8399ed0335048989415a12d13082b) else (if i < 298 then 0x7462890f507d24f89e8949ed2841934b132cd0b45ba2d1842c68444418536052e98ca55596a78950897cd3124169948865312aab else (if i < 299 then 0x686c6f8000797410800182a7815ad21949d095741d272667b3993c1ba1a8527a84219e864368b6415a2d903880f5c4aff56e485d else 0x3d1399e07cc254f1adc90d27899a41e2594a0ca4f8adba2dc78874d25008027ad87d3e352b6c1545ba0850d29bc81f49f9740258))))))))) else (if i < 450 then (if i < 375 then (if i < 337 then (if i < 318 then (if i < 309 then (if i < 304 then (if i < 302 then (if i < 301 then 0x5964d5e5b0e3808f0cfd9547743c4b09d20223a2b7a04a2969a4797240c0007884441e25e92bf941aa3195427a25124279202996 else 0x1bd40b902eaef291233137a7894db43d8dfabf40001e88f446ae5a28000000e8a4809e04000000785800120678961f2691202000) else (if i < 303 then 0x9154dcd3a09017d74abd896e127e5b2300008d83fb800256a765480c1fdc7aa784fa2404f5a7745afae492820003d121cd286872 else 0x705800120200048080000000006e7a0e516cb094c48000f12d4d45b28f12948a6447983a5d2bfe00000019b01ae43600000006c9)) else (if i < 306 then (if i < 305 then 0x6863ebd1500000004204000c3942eb0f85dc19981ca34d280e0b44c1f5d7c2acb00021a916e0000001e8c0007ad29b8001090000 else 0x25450380005fca3ccd74ac54188002490cc49a73bf543e81c76b4451d20a243c00b340000003c0b259a507891828000d22b66) else (if i < 307 then 0x3b9ace207695c58a152907292066b38f5802a9841cc824ee8fdf68da2dd0d2ad00000c1d0740006cf9e04f130b23c91e8129ed2b else (if i < 308 then 0x434a55168287e4661e05d52f8d26a32411dc7fc32d1eb5448ac14b3a0e5eb083a2f19eb5214e462a72dc14aa46b833297d32c7ad else 0x3f32405054b504399e001608b6057a6d89eea24092241101e8b6418a3ed1b07ad439a3f94aae3069421cd16c8394391e24f5a7c5)))) else (if i < 313 then (if i < 311 then (if i < 310 then 0x38591105366c2c2acf5a90141cc060f51079375af2a0509016489e25ac4d1e7b5b0c10747732b430e409e97c7cbadcd4b2a53 else 0x10d0c923fe20e58d08f07e7c2f20a47ce2859a556592a551ab8d16bf3b14d2330d202fd13c480000008b676500011ba000) else (if i < 312 then 0x439a1c92989573d6a2212ae3ea2269eb516c9014d2081144807a40bb1a5074fd254b23cd0e4bfd68ea0840008b1480aebd110a38 else 0x7cc0b30ff941c6773ed104290463621941587c068da0e43fe7734391eb51a688814b20e5c709c95fa800136c3518bb459507308d)) else (if i < 315 then (if i < 314 then 0x466391a52c8f31049e25b4af0642ea8a563083a3d147c1ce654d439a070f13197480b1ac51083a3f33db94489b05fca684f12c67 else 0x8f98000f5acb63d69f6d5dcdd5407aa851b28b6815aded8d67e644c446101e9b61139eb4f925853ca1e89072bf464329c6844000) else (if i < 316 then 0x481307cd727744159dd1008e3056f8270f9a82b05e9e891baac53d12e65ac6fe741d053911078348ba34d6229015b0b6e116e83a else (if i < 317 then 0x349d0d200040e1eb65d501405ca404f448880002a84001280043ce9cf5a81c1550c6435aa7f40ba6d8ee8c0c4c480290d2781 else 0x5ad4174f028b94aea1c9b209ee65ac9c10740006bb20e916e7893f31e257fae5461f1fdd7e28d88c3a7290d287e2051e89b40e78))))) else (if i < 327 then (if i < 322 then (if i < 320 then (if i < 319 then 0x26d80000008452cb9d9a9f76894275bdcda800043893bec4e3ab22dd192c0349ca7c59888fb4d22625cdae1a3d680013fa000 else 0x3cbaf451108393d68001d62d40480a8d516c8b645a20e51a677a0000001348a5462ba3764f704f00020e4f1277397ab524ef4d58) else (if i < 321 then 0x96721a553ef8d3ec8a4501e7a29de31fcf1283a3d6afc4000d1841ca91516cc5d4808940d2c95c4a8c48cb6cf9e22a21c982b1d2 else 0x3f021a8f12f6b5ad057520200095f500505600044c405d5c70b18939ef8f44d1d434208400115053a22214e8aac5bf9e09a7afe6)) else (if i < 324 then (if i < 323 then 0x2ecd4e47ed6e23cb90568724c4a4040000003c01eb63baa4345b3259c4683a5394a265968883d69eed0e478941c9e0c464f64 else 0x40dbe8a1f30384439e24f12dc358843819dcf1e5ba15d8000f6e00f9e249f485d5bb91c8f5a8fb4152e2d7faceb5a20001eb0774) else (if i < 325 then 0x58837198fabf14fba1997387fc3d69e254569546ed000120225600000014150da3c5ad7d7567893eeab290e622886f91b1414869 else (if i < 326 then 0x43f4ebd1752dd5f5b31112400066e80027f88733ba4431f388b73d31688f44c6641d1a85168f49000000135287e184b242192cc0 else 0x8d58421fa29b74344c0d3e2d5844c20e5a1afbc0f58db40009c444c11080008722cc9e260280000001dd13a66503ba26450748ba)))) else (if i < 332 then (if i < 329 then (if i < 328 then 0x49eadb9ca24343c49e018fa8f386c21a80007d00001dcd2060003e22ff4ee6f89320b24e5a07a8480a2214168d33f3a0ae1781de else 0x4883de80012f43c0a7c57fa95b0001e88a78ed785d9ebd5de2996a41fdd2029a4437a405312c5245bab1516e7a1983235cf44a8b) else (if i < 330 then 0x435a34dad882b64c32e80008284394f5901ef5e21cce90ae901540dc0f1e6309578bacb116ec2841035954f88a959297c4f408dd else (if i < 331 then 0x44a5602a7695b1eed7fa7893ba0c20f060000000001c7e7ad59e19990747a60001e8a38000061c2cb000082b8a2b240000000 else 0x55a01e10730c73ba2fe5072b0f3eea3ec0008724341eb40007ad00024040000005509e9d072a2400000000006dd2e628922b89a5))) else (if i < 334 then (if i < 333 then 0x41d22d9e2c40013922dd056802086ad7d0e40003c00000f12f497f5b261ade7743c4a579998000000272d1108725fea691038877 else 0x31933390d28e25fa05b55472a72cdb1ddb3cc5902c2071b4800000023ed8720006e3394c00000000013f96207a23f82eda7f0ec0) else (if i < 335 then 0xb02bcdf54885415a308f5ab9941d2bbc00083a0002fe54001494f8a65989c88850f2c88f02c96414cff4ee6b440af403582e669 else (if i < 336 then 0x4c1a0acf54e9e4442625de8bfd5fa446cf5a7c5777a41d2a03d94393a8cf068f7434a04a7b28683d6a5bd89c01b81a9fb8a54a12 else 0x694a6dd206a24700a30cf5a28c6ef20e97acc0b45e8de50d0774369a7c53e60df3c0b24a5449013d6a1ccee8f1b64b2624f12983)))))) else (if i < 356 then (if i < 346 then (if i < 341 then (if i < 339 then (if i < 338 then 0x434a1cd21534163e9eb59dcc0a3d327c536082b6cea66520282b70030a000000447bace59069b663935cd6dcc833fc39c6494f30 else 0x908b1ed0727a23d104f902e86833f2b492a258f495203d76c86945b9e89072c766620b2576a873418b1d8ee8a383d10001056ca5) else (if i < 340 then 0x652ad690e67e06891dd192d1494d3a5011ba8f341c9e89bb45e43ba21cd2027a25f113f0fc879740b9eb51b0f4d6623120f12873 else 0x4c4ac625148d04abb5c92aabf44e521a96ce8d93f0336225506a4809e252a87805a9234d40eb933d115ad1ba81c770b32916ed61)) else (if i < 343 then (if i < 342 then 0x558a6514b2aa1480b05543699747da8a80cad438a2b874f12b757beca44ee8a196f12f8136ec90480a084f128af3b90269c210d5 else 0x5b82bf40009a448531450d302544c20e9aeab3c538a7f1130b995fc1074f8aa637fe2eb51eecfa3c4a404d208882831dd11ccaa8) else (if i < 344 then 0x3ba2b5116e7ad45b1dd0f8ade04bdb2d50727ae4ae34a00008b7434a5b56287e03f9ad711107a23c4a0c4f7688852ca2f9920f2e else (if i < 345 then 0x8b320e54129572379e0111078945ba85cf4d2724c4b2dd1649834f8b1ad2021e251246a5c8ef304ba2d2e12633a9ff9e5c2fcccc else 0x3e2a261c3917d6b0ae78ee88b6439c3a193a18046481ad0e40cb45e4d8dea041a4342a1d2f89d0459a46944a7e0410b32e1788e5)))) else (if i < 351 then (if i < 348 then (if i < 347 then 0x45ba2a148688a4dea5d4ee88cd8a420e596adfb5c9a4053d488841cbfbd050aa17059e0d16e12c3c4bf35ba477416321cd1aea22 else 0x6cb9eb5e124954bc0f94f028204c19eb517a7e66d3c1c87a31512059dd159ce1034b991902e8b7401a5f8f449b73d69e193e2885) else (if i < 349 then 0x3d81edcf589c56619e98f5a872538a0713688ba0000001858526708a0ac000a24367196131200047da2d9090de565b27c52087a8 else (if i < 350 then 0x73783a8f449010004804000dda3e2a2440005083ba2404bfcca541c9e258aaa2c49fcc59056839793a2dd32ea24828c5d4f06176 else 0x1dd1fd07a23ff21a4efcfa8897234d6e087e41ca81d1510cd3d41dd0f120000001dc9ede99600020e5b0e64b7f42590000ae1))) else (if i < 353 then (if i < 352 then 0x2691e00940550a76516e7a200020e4fe0780407bb990729de000235e7cac273c49f1d0387744c4a08187305853e3cae3c49bd else 0x3c49dd196e8b73c4c9413727a21fba1cd7fa3659628000f500008331e8a608a967e1cc052809d0693a659f3e0007cc9dd12b8d32) else (if i < 354 then 0x378827c000adf00000011100006aa1a6541482e85b20ac5a68210003c652ae79e00043ec00073c3ba40610567a85ca1e912027a8 else (if i < 355 then 0x44b9ea0ee86ee452000160c000985957c00140b61a000000000077232e4f7e9f1583000000000045b8001d5483f000207104ec3e else 0x440b5c53ec68659c31fcf5a47c7e7a221ad8839662084531279700024297e8dfa53cb36c00000058a22d8f2ef8d00046b9a02e61))))) else (if i < 365 then (if i < 360 then (if i < 358 then (if i < 357 then 0x863c119eb000043b0001072b72479c62c000eda2b82374c41014000245c4ee00053e4c6d5a4a5966220e52028bd4499765c548b7 else 0x43921a4ff87a23d6bec902882b4c4a829202a7b37a21a63808394a0a4050d282b3d434416608176531fc0000a79480a1c8366b13) else (if i < 359 then 0x5beac18f941e35bf97ae214e6546c1e254e2a9a3e8107ded6f9e5628ddde631267e7a0e52027893bd20acf5a7a241ca4050fc888 else 0x54b4e20f12940428b0e8000839000242500cc3b41ca1b1bb4bc93dca7bdb4a820974ac6994ad8e47dc17dc0e8bb81c298d313423)) else (if i < 362 then (if i < 361 then 0x45da0e94f01c651610a8000da400022d1f9e0007a6b5fc000d7e000262573c0000002cc113a7a03d6c6ccfaa7025998f31962b5f else 0x434b768044901531c281d52f5a434abbd50ea793c4a1a50d07894cb22ddb02989442a324f1283974f2070f129fe3c4a6f623cbe8) else (if i < 363 then 0x95ca6d51c4b93456a1a132f20c0ec800105683803a00ccaf683a3e1354243618b3d6a404ce27a24109e89e6b3c6449afd6176827 else (if i < 364 then 0x195b2d9ac2cca458a1596bf0d058c1e5d2027ad407a0e56beea945ba738b76a243e2a1a54a67ad55f21a131128d8c51eb4f00b05 else 0x5052404faa85463fb31129ca4f87ca4045f23669f1306e2748b125437ddc18e9641c9284650a243e2b2304e8a243d12738fbab9e)))) else (if i < 370 then (if i < 367 then (if i < 366 then 0x503a1ccfc078963b2b40e72f8d5990ff1166a05480a4190d08686520001d52773041a0ea284cea43fb40934a7ad41facb186611f else 0x3c4a2f54048fb9db45ac9a0a71415afd14480009bd31d9946a3284c4da53927a281900012a8901516bc5d4c088d427a35d528b10) else (if i < 368 then 0x88033ad01ef3153da084f451135bba8b5d620004e522dd0560005f020edac304d3239910f447747c224f968880340b9edd634000 else (if i < 369 then 0x4e5a65998c7c64093fb8000a2437a80013128cc000000109e000624a0ad4492113c4a0e40000000003c3571ef1d72eb74a108839 else 0x41bac040009a43d6834cee72b25e9a0dcf940003c09e080000000001e24d0600054f294507400096532fdf2e0007d28000000dc7))) else (if i < 372 then (if i < 371 then 0x4660c49fcca2f41d20e907286853a26850e49ca41cb310fe07ad48527c527c8216d238f51ba7ad70f22ce066ddf53224f83a2839 else 0x3e822dd0d000041d000000077489834350cc95405e21a60ecfb24331e5d110b775a222dd2aecc49099e891ac95e44a3f2d20325c) else (if i < 373 then 0x65ba2a5214df6575cad41307994a213d4f131f87db9fdd3711fc3d1476986a54b8b99e244bec7f0fa23224de00061c8001110ac5 else (if i < 374 then 0x5af8000000a3e41ca0e80008724108000000c9341d22dd16265e4809f2e0b0ad848ab6690d2d0c3d329d22f200045bb8f9a22d54 else 0x5d62409c7a7a18d643d085880441ca4053486f83cba848000c90480ac4cf784784db20ad60306d00022da09ea723c0acb10d4872))))))) else (if i < 412 then (if i < 393 then (if i < 384 then (if i < 379 then (if i < 377 then (if i < 376 then 0x629b2fddcc9015121e25da45a6417b5850baaac459835664b3cf60abd6660702b45c9eb50422d75fa203c362f23410c2020ea7c7 else 0x5feba0946ad5e45d1f80b8e789407a082426cb60000000000c0f80b2916578000481a0e55d68b464b1e24f5a87251aab3d32cd4c) else (if i < 378 then 0x3c4b9641708b73c19f350e47a154f0a5183d02e9799dd10d27e03dda4049108860002891d4ec2b40bbb194f0873559274263a86f else 0x6a04540007740001250f120003f49f81c0a000000000166c8b43d110dcffaff600028ed3269a833e20e4f127cf3ba085cf449a4)) else (if i < 381 then (if i < 380 then 0x4100c594c07ad00031a0000a067c29ef54f87890cc2405a9b3f600028100008053c4a625560e355bba96889eb130002404bca000 else 0x480a0e58727a85962cba06eac1879bedd3129034399eed3e2839127ae68f5b30d0e024051f678955f9dd1394a24470000141e000) else (if i < 382 then 0x9b1d9d3e080f44443f984b3303129e254dcc0d9ee22c5114e8b41d1e88e968df4c434cd4909dd6e92e1d8d8888410b81d312030 else (if i < 383 then 0x633a1a19b8d083c4b58dc1600045bb2961827e64392e25f248984ec1dd00000005a2b4bc00000019600023be7974441eb5906100 else 0x503237568ccb64ada070fe89f9612209d348adf4eba2dd074dd23c4a6f4000f014a60b59202b830004c880008a64c49dc9bd4839)))) else (if i < 388 then (if i < 386 then (if i < 385 then 0x81430f532312700024053487ed45cad462989614a4bfdc1108690cfaa8498452b5b0a8c5542c8300000015e000055ebcdd1685ee else 0x4921e25926868429bec9564a0773c149d394d7b82c9dcd4947745199dd19fc5164aa317c0a298939a21c93788713f040511e6000) else (if i < 387 then 0x2d1a405baa7223f8203d65c82385e2cb209443f5318000000772332a0e57160c151b9e054eef3f251a22125aaec7bb2f409f0dc9 else 0x8a8c2a9588a24475c6110729d0434aff5f02a163ba20ac2b85333c4a99db4e77445b203c9684b05832221042789845a0e9a2eb2e)) else (if i < 390 then (if i < 389 then 0x3ba24294a8f7f8a321c97fa7fd3f32625448cb500026254b30d25c59e8531317c41cb3f5054bf919ba28d3e880c81aa3dd110e9c else 0x7270000000b993d420e8000000000456d07293b51208d203cdd34f81888f4503511fb4f4000ac540722dc0008fb000485c000898) else (if i < 391 then 0x5e63a357e8c68410a0e560ca273c4a22000000002ba49916e79900030f80008c6000407e60451f64801660c080641d36700007ee else (if i < 392 then 0x1ea1f154147a505114146064d23f0451e1be839978376e4fe8738a705e673ac68464b0e40009b25c4a79102e8b759631d91632ff else 0x3f3a548f127e000000010e683a4808000a84c534cd1734000b733f00000000a140003bf40009e40000001212b430003001110839))))) else (if i < 402 then (if i < 397 then (if i < 395 then (if i < 394 then 0x45bafe5da68b72e19e88b2688e66c34a0a640000002891dd8000480800116e29a7181e0d34800041bce7e70a9830002fac7c6000 else 0x9ec000135c7d05feb83d16c00041580026baefb42e9ff4f5a8885f823c9390cd95122319348000000000000000061c919d2088b7) else (if i < 396 then 0x41c8cc9efeca50001e050c0b4c44c16b154329c61a9f25a3c88831fc2516dc7894531f9e66a80e652b3c138480245b800040d3b5 else 0x45b819955e7806b9a0e5f9e8b74780425072a6863da2d048411a46348c90727637c0ba7d8a400067e45ee21cb0615c37e10fc930)) else (if i < 399 then (if i < 398 then 0x41c9e8800081b7d222993129bd5f51a35e60b9059d255decafc1652ad7d85083a63e984cf02a0c4c1aac59c88d33fea2d91ee000 else 0x435bee0000aef00020e96e49fd78a44b4f129fd550000225a8b63161f15620e6641580010d23420fd80003b8cfc4279e24000a16) else (if i < 400 then 0x815ac81202aed308a570ef701e45cba01322de840e0001a3a8a89ac00011ee903000238d0d2fbf65b8000ed80007202404f1269f else (if i < 401 then 0x3c49e78fb6a243ba20e536caaa4f8878102f1156a8222504093e000000145ab5f0002b8d36c287000000101e8d798d0000e2081c else 0x444b474f5a7743d721a502502716a1c3d07282f69ba968f124a295e9afd1a704361f3a81ea8d01434c218f1320654b2691563103)))) else (if i < 407 then (if i < 404 then (if i < 403 then 0x3c4a2dd09b1ed8742a60f129004378000ffa000040a0b52de00065fa09400082b52c82c994aaa1000349d27c7885884df935a692 else 0x5971fdcfcc7803c4a0e9f1a83979bb23137a9b63e58038df87804394d1d6347e262728b59bae1140e4540f129893d69e051f60e1) else (if i < 405 then 0x587c90d1ba9029e623490d30993c0a4063eeb2e3fbbf05e047f0982a5d8fceb5f77f04f0ff26319b0c4e13128b70003578328872 else (if i < 406 then 0x3d69a6d038f593d6bfe90e6b2547988958faf30415a6ea3487a83f2bb011ff03e3d442113128b74c4a1cd4aa97c3b9a0e5076ba1 else 0x7bfc37804877372fa404f2e8db84c2659218eaf83bb4790d302843120ae08510172426751a881c3c49e14b511134cb4154ee84bf))) else (if i < 409 then (if i < 408 then 0x9a78a099944064cb24c8f510054abb31116cc833f02428af09ce6812555fa2be24d230fd6590b59949f99988549439a7cd21078f else 0x5c910d91266fa70a9e240000004deab7c00000045b1eb4f4478945bc60a7f20002c0a65d5109574e4b63cf480009011eb4370901) else (if i < 410 then 0x2959c004de7d9a9c9b9e9a14278c865eca2a3c4ad10f4c00045b000000055e4440000000e3a3d6c7580000004aa3da4000959 else (if i < 411 then 0x294ae6437b11946c37f1bc09b74a020acf38ee0698a4f8c5c85c3ddadc12a62a0818b2d8eeefbe82721c800083a0000000000000 else 0x3d6ad180ce476439c74520277b41cb0e53a200077e20e91f6e4c0004af9038d2a48521cd3071b04f880005b2fd64809e0cfcd33e)))))) else (if i < 431 then (if i < 421 then (if i < 416 then (if i < 414 then (if i < 413 then 0x4deaa59246a1c444180432082b41ca9f10560000000002822a2e40146e520c0005121e0d5420000e7162559f3c200000019207a8 else 0x6c5a2dd42a8b600021c998e00006629814f88983c0b6a8bfa00025db408f509a13b99dc8000ca662a8002824f03000000205682b) else (if i < 415 then 0x5151a60f1200045b2b16190c904aca2d96205e141d347000125145e80000007f63c4acb800095c00026dd0e69013c4b360a2a901 else 0x4aa4e55c648fb580a05e6249c83c0a891870d730d083ad352aa145dad0d6208db3d6bb95038ca44f1b77555f2f5681256d394dcd)) else (if i < 418 then (if i < 417 then 0x3dba1a5f708880e3ad10f12c6c45ba1a19209015ab28912147a281f1c361405d74a021c977ec834db20e50520086d2a32192f32a else 0x6b0a61540e0008d13f31af8839754c70d17c7a23d4000061914a4b2c2c414e00064900000000000000d14f449ca3d69e895429af) else (if i < 419 then 0x633289196a0004c41eb417c0005d99dd132c00045b800000086946e87a11107bb00011d40000000000001f30a743ba0000f44ef7 else (if i < 420 then 0x503a6d90688dd1af0000000f2e40ba374000423298800164a00000030e67be000000243902e87241c80011107890001e040009b6 else 0x41d2275edc0004d23cc158c0003c521756fa80f0002d8419200000000011d27fd3d6c8c9f061aa6c74ca178886901c20e463e2f7)))) else (if i < 426 then (if i < 423 then (if i < 422 then 0x6a19e8c0000004a99e265bc83968d3478b5429d522b094ee8fc39c23769a4ed1d1f71f8149ec615a30a3ddbab5f4c41e890561f8 else 0x550c07d18c08d438a19085d014659378d2b8a2445ba45d9153e36e79dd000000043430540000008101bcd6e40005faa8f4f32868) else (if i < 424 then 0x3e29e25056b744343394d4e9b63bdb280f44a247059f810d84444441e89312780434cb310e52fd7b7a0e520485d57f28e0ee9397 else (if i < 425 then 0x43428b58fe9a44c89ff10049b9641be4cf0078915f32411f6ee34c28408ee6cb766224054264a54aa3604f1290a9c731fcf8a839 else 0x41ca82a7f6fc64391e2400cc7f46c160a75caa143932a5f081a938400f2380b01512260d0725d046b1eb516e888693a64cb167ad))) else (if i < 428 then (if i < 427 then 0x3542208f5b38064c3bb12027f73a8449d9868ab3c4b374000c983d14a153e2000545bdb8bf482a00000012a2b2c777206e73c931 else 0x234c0008694a935a0a48b1058d13d0ee53f44332854aeedd241d4a7107e97d45bb741b8ccde539000103e9968cba1a4000e5d) else (if i < 429 then 0x464ab580000005bb9f9903af2e4f880010d101b45b1e88f500000002a659728033e28000f5adf63fc2a84f1482a0003d8c13aa02 else (if i < 430 then 0x70e48c0f7e85f41d11a90747ad447354501f1125af9e5c926e86535393c79a7ad00042c000000000020e4000b16000000251c869 else 0x55621ce1e8a35232cb5062ee01612a6a594ac900c9c5c00007a23ba453510a7805afa1a0f767894aa1e8907294145c2404f5a901))))) else (if i < 440 then (if i < 435 then (if i < 433 then (if i < 432 then 0x7be0001e5071c43c932dc567895193769d22000480a0e5d308729a231fc1807893d6bee144881b45b9e2507477478aa7f102f296 else 0x3d122220da1ab1f0254d9b200087e80000000007c2a03da1aac542b2008ef67a200000000008b741022c56ba7802f4b361a2c5be) else (if i < 434 then 0x41c93440008c940e000000128f00000010a88390000001322c683fbccfd4c68d370131d91668729bea085fc0869134b438f1311d else 0x641b1d998a7a241d000268290a50d1e00cd8b6f207ac619aa0004603891202c7d43dc471202015000360d7e80000001f81312a72)) else (if i < 437 then (if i < 436 then 0x3dd2f8171e0001104845b66d710003e140e220d3d6862585e0003c4a0e4ff8a603d6a8250571f63d6a0a99e87ad480a0e4f4e000 else 0x480ac4190725692c9f74f430fe3d4074cf128393e4a1cd32c8b628b94f5f7c9a400026d8246cf34809eb57267833cca7261b67ad) else (if i < 438 then 0x4349e2436c825536b5c50d08730001f786e4f5141c9e5d2027746c7b0e50e2d287e02321202dc7538a9e116c789716b8f59207ad else (if i < 439 then 0x77822f507283944420705d29a43c4c841bbee524349fc19ea7ad62c20ea35e83a464a571b647894aa96a6198aea5122890f76c6b else 0x415a6dc0009a44393eaa3128395a21e05626873581b68d39338668135c5fa2bfc07fa40501ee1e45449e503806e479a55d3ee989)))) else (if i < 445 then (if i < 442 then (if i < 441 then 0x7242e640009c06f62d60a0490143f24050d2b3a4b737f400089b5b980000007ad41c9eb54b4989778278da022ec9074f0d2a88f1 else 0x22553e27ad4d09eb5942cef480a0e9bad3a000039e0fcd1e8580a624f8a86900034457fab885fe9eb5306c555ea11fd110000) else (if i < 443 then 0x84038943406ec690000117a90154e9eb504c8d73c4803516ec838c332060c6774717c8c19d03e62c31dd0f8a90164bb409fbaf67 else (if i < 444 then 0x1056903434c23c00098d00040400000000003860000adf4aa28b4000c866140000000ae43d6a1c800000075322cd94ac16 else 0x6ed1e8800050f3cb9e240007cda130bcc43cb1041d33ee28a78941d2c1981e7bb45a088d59e79700026459dc0004442ff4434000))) else (if i < 447 then (if i < 446 then 0x78d2e14001003823800172e7a200016f13760005af4495f4600022634f5bb4e604ad1dd00b60004392c9582a16865b21a4386f20 else 0x4158000f00bf44c4bbbd01ea7c8c7a6250e47890003aa1214ca5000289116c55300020acfe07835809e88252a24000343a112f8d) else (if i < 448 then 0x3a64f768660001e88c1ef6995a91597fa0006333104000a595f6a890000d3e7f58001214c905971dd10d2856407ba580001f3 else (if i < 449 then 0xf44000434ac410560ae3c4a60d0e6838434a03c000a3641580012022303c4a9c5c1893e3c0800000077443ea0e4f5a8a6 else 0x26c939d128acf45b8000c527745feb9c91eeb3d208800284a48c3d69495662ef67261e5c00083900001691ae8395108000818000)))))))) else (if i < 525 then (if i < 487 then (if i < 468 then (if i < 459 then (if i < 454 then (if i < 452 then (if i < 451 then 0x1871e2605695449f23ccf130885961e050e4d899d180008bc83964b21a116e000000000112cd1e6b0a324f5a8814d4224d038c20 else 0xf09dd10ba71541cb5a4f5af17772b8c105600000034f268c8173b9b97d214ef00003fca12ef6938e80002767ad8742f8d040812) else (if i < 453 then 0x94fa2cd82a7e018c2090f44bf44f29eb59b68b23d12221bb88738289eb4f5e8de3b9a5565dada13d6a1a139c3116652c41b39081 else 0x39aa708ee93e94c732bd8049014cb22dcc60c968a01788eed111255c7f9d80da90001dd14480005ec2ac8f5131c3d1339a4b07ad)) else (if i < 456 then (if i < 455 then 0x3d325693e211952f8494000f7c00022400f200068bb6050e490141ccc9139d3a97001eb40009830000000f44cba391d019110989 else 0x60cb5ddd6048f00026d80000003c42070f5a45840780000000006deb768ee8ed05c822dd07200041f80010d287e02e203cf5ab2e) else (if i < 457 then 0x48080012ae9e34db9330af4aa10003e7e2f80000001b6571a9cf520b64400100640d800172000000022212aa0009319eb400085d else (if i < 458 then 0x2ff40001f1262a2d91aaf7285dcc26220ba12abc4b5a4c85d4aa23cc0000003d134386200007919e2400090a1e90000000f18 else 0x9132e41df8b5d3c4800000000000022de72c93e3ee9e250c881b00028e8348d9140e0000f128b14c484493128b70002e01312000)))) else (if i < 463 then (if i < 461 then (if i < 460 then 0x6eda621454b2e480cb69202c964104d250728c841d0000c0f13c6464a99a3d17e167a5d27127a8000240400000001580000013b3 else 0x415aa590d313b666acd5f1a8394440124c3e7a141d3709372f8d1eac6f0f4490141d2cb9d4c8b6837bd98f5a7a241ca0c4fcc901) else (if i < 462 then 0x4aab57a07cc7f48092f9048e6176d28910caac54441e98cf52343b9a33104ea106464d590d08fb4852d192eac0b45bacb94f8d01 else 0x83e20e50cc8b64349dd0ee88fb4fe9f9a6c505d0da80010730e94db36e9c98cc443e28b10d2888480a3ed0c28b75362408f5a872)) else (if i < 465 then (if i < 464 then 0x3c4a0e516e9e342b3d85ca307146e9e250768ee3dbad3101e5444c6a555074a493d12e782362374343d182151c046ba69198851d else 0x4d221c956ab0643fc31d0d27ad3cb9e0189c8dd592224d0d2989402205d2031fb439c205064952771a405074e313d33465c52901) else (if i < 466 then 0x4a03ce16208396d2c21116c84270f245d22229241d4d31542ed448208a5198b935afa98cf5a72b41ca6249ba95e6273d694c6da4 else (if i < 467 then 0x6d21dd1056da65d525fcf44b5f3c0205d620680459b6090752e641cc32879f0160a7a3ee1768676a12c4e0ce7a24c4b1a1042fe8 else 0x5fc432d6bea24582a7c47e0c904f8a5a9a5501041d0094d40781439ac40368e305c81b513ce7e046c2f8c0647bb3dc9e0518a789))))) else (if i < 477 then (if i < 472 then (if i < 470 then (if i < 469 then 0x4f39a90dd987020ad312b9f6b1a070f1310845b1eb5f24d009179e2518c84241d1e055da7f041596513b49d09c8a2d882e169 else 0x79c21cd38ea8665b9fdd0c29896110001ee8f5e1984b85a04b976aca03d07281c41cb3745f862d6b72d7de6ee570002405072789) else (if i < 471 then 0x62705410729ce464a3b50ba82d3d1226124a8b79e39f154e28d84d1800117a68c415a60834e0008614d1502e51c00004a117aada else 0x3cb8a917128d341c9ff10e4e9b6a689e8f9a7f715395fd3ee7a14aaab1901ecc405549695be9b1306be40ee83ec44420e91f6872)) else (if i < 474 then (if i < 473 then 0x3c49f70796aa13d088ed1ba7896b0a220fc48884782215a3e872786b5cdd5219638fa1a66b880b4351dd12047fd6651e89f248d3 else 0xee686172eaddcf130514aa26260d678046fb6956e513c4aa24455d0c2558d22dcf44adf3ba363a09a0000ee9af1464090) else (if i < 475 then 0x439a7c4f028b1480a780f40d1d54f481065ea4061f21cccea9575381e0166290412a40f936d2d654b20e40007b77f88001d92000 else (if i < 476 then 0x4be2e6501e0003b9a1b101ac4d3c19f80f44a2444700012020004108000d111e4834a94216e9010000000f1498953a26266cc774 else 0x5122b44000b703e2c47e7648b74fe8cd1dd6a06415a55cee8a834d4ad18f9883925921c8f5ae7f439ae952a80004c409e25f4872)))) else (if i < 482 then (if i < 479 then (if i < 478 then 0x46b8c044fca2445b28d554283953c1c5e482a9447ba0e901ea107cbcea9d72bf95e78219072f1e45ba0ade708b745ba60ce9f20f else 0x6d281a50733683ba21a8f2c8d383aa54d4488b7672b700ee8a3845bb92db48c25439bcd93c711f59fa594f068883b2225a3d4989) else (if i < 480 then 0x4c4c7280008bd557a2c53480003d1000144820346330291ea0008709b851b000036bb1260f6a0735b3028f5a89845a0cb974c167 else (if i < 481 then 0x22cd36cec96c6c061440ecf676265916800040e37acf128730002404f44b2c4feaa8400000053a9e614f28d345d33e9280000 else 0x537a6f5d6600093927e91a68b159600005907e6768b5092702c1000000000080f42b2a861200003dbaa11ae08884443ee4000298))) else (if i < 484 then (if i < 483 then 0x3d137166ca0b541ca5ed720a35571a174ee886956ca405cf2a246f38afd0400a8442b1a20b28723f03a2519a5a144442b1073312 else 0x40d9e0645cea55a51f418fea982802a859568725a921c620a7898d8b6390e735947ea9cc286ec744419dcee8d515628f7e66681b) else (if i < 485 then 0x3d11e251ee5db5b422dd07297e5502ff58d48d84109eb52a8e3451aa4017123fa3528bbd182c9340ba40a5f883a4393dee49266e else (if i < 486 then 0x4a8c0dd072ab26c54400f12b107cd40d80006f67bc8c89f7cb3a480a67c000c7f4e49ce10e682b4c4c568f2c8f341ca65904310d else 0x44fc8c93987a80fd22de290a2445ba1c8f5af937d38b29040873407a2210748d73d6af19850ef1434a03847cdf95afccc534881c)))))) else (if i < 506 then (if i < 496 then (if i < 491 then (if i < 489 then (if i < 488 then 0x5061e8a7c21db3afabacee87733d02534a7cd0286022dd9ba9f1480c0e920268e8761ca116cf623d44f750d2b2c4dbaa04ee8f43 else 0x5c720ac05285d504a2d8992a0741d3261cf490a434a0e511087214b9275620839142c2fde70b2e6a3a2cd21483970529b50e6d8f) else (if i < 490 then 0xa0100f916cbfd54da890ee836a4a0237490686c481b13dd98f485962b1a48a98a1fa20e4f92f7c1a02cd1a8889804da0ad620dda else 0x48080012607a664c4ac0ee6cee588256e832869410adc5028f37415a5b5234afc3f3a535674cc86131e98f02b2e718209cf5a564)) else (if i < 493 then (if i < 492 then 0x5808f5921486943900015b8dff3e520e50728884c4a81120282b76500012d800000026911be8d56de9eb51e689b4441769312839 else 0x27dc00000000000012089be41ca98dde800053d80000000005963638dbec9a5631ee19209a445b4ce510283a7883bfd0d204c) else (if i < 494 then 0x669bed27d80006a6b03d236e550002fc4f449023ba2819148c960003572812000297bbe10360615fe80000000003ba0000000000 else (if i < 495 then 0x96d9e5d7c493456280014f27789f51eed448fe6538adfc00045c6b09e240006747c6a361312566800a4061f08f34c4abb9e8a000 else 0x5ebb46963529729a8cd62be87373200014b4980538b78c0007a82aa3fe10d28f33eeaa84000f840000000f4483a85e2428000bca)))) else (if i < 501 then (if i < 498 then (if i < 497 then 0x5fa915560c7f74f89e01264dc759820713488026af9f68f448b63c52f11c1840d4809e893f6b3a7cb2f74f1278900000013d2000 else 0x415c20546a0004dbae391f71bb0c224348e68395053c7cf428b600039916e49a974732dd04299140d8848652ae368ea765202000) else (if i < 499 then 0x10560004d22221072000209000111c81b410a519072a715880000e741712381dd151686900003c258c888407a405266261 else (if i < 500 then 0x3fe80010e71ed66c04f529c7ad0c8800178a78900020f80008b65ae8000c72a5912b9eb5c7e0005508000f5b1b56bc8548000a24 else 0x3d6a890b71048503c6d52827736222659192c6e001afd02852097f09dc9038820434a40682e00000021c99b04b741d200d40283a))) else (if i < 503 then (if i < 502 then 0x700cce116ed363aa1ea12b43271343ef10d0c52439b5352aab3777222dcf447896ac33350721c99c12ea0eb0e5d400a541e6e643 else 0x74400012b87743ba3dc91de7a268e8001e9283a3301eb516e1566b6a00dd268215feabfd94a99136122da2ba8883c19e250e4e44) else (if i < 504 then 0x4c42551b141be45b2bbda588213ba20ad8140000004659ed6c068809fc235812d44425bd6ca8684cdc611920868955b0e01e28b6 else (if i < 505 then 0x60881bd102cc459610add94fb77e61840016839444205d5c6b6c832a6257fe8721baa8bd67e8f068399b4ee88b43d41e8917ca10 else 0x45b9dd1b527727d029c511113e3d6a0e5a3aa247561eed65c7796142b7d65c868356ae40f12c764773a28e8e7a10001e0596a873))))) else (if i < 515 then (if i < 510 then (if i < 508 then (if i < 507 then 0x7e787b93949e363321a09cadd290f20acf3111553c493d1bb386550c6cd1ba9ce3f022096e0b9040e2d190e87a654fa299414dd2 else 0xa03ac4d0bb1de41fa0710440005eccb1121478941ba96515287293720710d05b05fc2c18e7c88a71eaff56c92b44c4a6d926925d) else (if i < 509 then 0x47da41267d02843420e90d07e62d00c9587cb4685fb800f8b027407b6890742414a2a0a90e6f0284db2d136e83945bb7e102e868 else 0x3d12ff54f835a58a32595c4b1a0b7181956600000019fc0007ad0003949f028988a0242c000c7d7f43010f127ad4f886e910a8b7)) else (if i < 512 then (if i < 511 then 0x32dd01f09800020fd056000020a0e4f44ab63c48b55296cd845d3040f5a80f87f34092aa12661cb15558a7a074b800116e83a else 0x7a69dcd3128b700021a11ba00000022e8fee8f300000010748c943f1d08000a243900001a9c7ad3d127c4fe0c148ac3b21202ffd) else (if i < 513 then 0x48938f919e83943982551744535b8382da049bd6ed2ddd0e6fc7480b7fcf5a7899b72360fc2b384e745f10008d34108b814483de else (if i < 514 then 0x24061e899685fa7da38902e480a0822ae8960001ea0dded230002405e747bb7084a862ab3a046ea1cc98705e828006582937f else 0x9742c416e083a776a1ce0560008902f800008730000000f42b9368aa404fa07745358001f8a7cf3f000000008b44109959e5ae48)))) else (if i < 520 then (if i < 517 then (if i < 516 then 0x368a0710e48394c4b1a00006c132880000008393ba21a5488aa19011dd0f5ab80594a0e4f12a8786344a1c3882b3c5b1d4f76000 else 0x2032d60a29bd620a0800009e294cadc1074528415a5d5edc00021e27b1b3c781469bbbc63889341ca0ad89e63c3c1a2dd2027f5) else (if i < 518 then 0x34b111e7f70002a85ac2a984781fd23b4b8d51222d8f5a7ad9354f50cc6bfd000000000036900015cd072bfd2f3a0ac000ddd else (if i < 519 then 0x4aa1eb4f02ced407c33cf1277b8a1a1a4fa07ad45b830da9c9012c833b84188b641d1e2412ca4f00032590768b78fa26a644c9bd else 0xa1020851e69573d6bc651bd2153dd9dd15e73115fe9c79b3ee434809dd121490147da0bc5068686b9a3325110dd4dea8d5e12be3))) else (if i < 522 then (if i < 521 then 0x480800125e0004809d045f4aa13d6bc6554290145b23000008943ba20b516cb107b91e0d16c9836cca2c60087747b020f960e839 else 0x6952389956fc52b93ec9af8b1059d36919768940d421d92f68f73cbb9f0000a245ec20e50d090081f22da788da14348001168679) else (if i < 523 then 0x499000000060a98d0cd683a8cbc0dc000a1145bacb00007891b71f80ee88f40001eee21acd23e820e9aa08683c49f821ee781 else (if i < 524 then 0x1a848f90049ce439269102ee6b02fc2842448396643261312bc80002dc0000fda00029290390f244fb2419d87c54be8000f5a000 else 0x3c62dc10729013d11dd18f7389592044dbb0839434c9d134c61c79300010d2bf9580bbe184a8699092f461027743dda405040cc4))))))) else (if i < 562 then (if i < 543 then (if i < 534 then (if i < 529 then (if i < 527 then (if i < 526 then 0x45a8f444ef77a9e88ee60001afa1a639086912397a91e67a23d6b54c92c3d30000000000000634c6d800078a439a3754c2869 else 0x76f9e8800080f4da0000f12dda4febb38c849d0933a36c0000f93a99a758ec9c141cb0ed1e10c24809f14fee000847298cee87a2) else (if i < 528 then 0x40e2298f2edda47822dd1926cb3d43578f128c841ca3dd16299c4852c513732005af9e25e0ec9348544f190678969823ee3ac000 else 0x41cb5619070e43d12628ee878062db055368ad865b274d0d27e68bf20e50727976129e89d52f3c40b81f11a71d875109764c4a24)) else (if i < 531 then (if i < 530 then 0x41b9f259b11ad51224a0fe8a749c9a0f50565c245b21cde1c989705a5610be98941d2e64f44b5f59fba850d2f045c4a0e4e1883a else 0x3c48001096bac354a590ee87ad000320d2ba5ed64d9eb4faf0b3698bb48ffa917771be4d038c7f8e81e251368d856321c8f44888) else (if i < 532 then 0x41c9de8068a2446da691c7cb4621abdc132287266ad06247a8b7516a2210948070e29e1dcdca2d00020e80007e95d74ec90d281b else (if i < 533 then 0x81a000000078148924b802033140bbc5d9bac963d31e892a4904439912540eb2e48b4ae91f685548f39916be7b70001eb4d707e0 else 0x5b1a394498f2f614a0e594278964d9e0d2b6b8934124067a2d7f9f73c8da845c400031aa13c8697a9a404f12a2451226dcc4c839)))) else (if i < 538 then (if i < 536 then (if i < 535 then 0x43421a575c4915aa1f8116e0003cb9eb51308b65afa9f121477451222ccf4288870f1ea14e88f74159cb28187a83ba345df708dd else 0x47d8aea4d31463d1241162082a3e79198f06bf5938ccd936f19a4d2011d6202f85feb7658f67814441fc21b098987323250d2827) else (if i < 537 then 0x43422c558a7e06ed20d099c00042eb7fd42083a00004d1fa282b5d180012027970002a50000d8d85da50000000065b2251756855 else 0x17f26108d800020e988eec86ed2b8d2a88d800000010e000040780d50388883b932d50747a24741e04f5ab756a721a4b8cea9)) else (if i < 540 then (if i < 539 then 0x1f933126aaa4f0000001448cab0000000f440007b73d5156ab2e56fd068f12a24366a7240012785971e5d1dc817434ad7c000e5a else 0x694357527c9ef649173d202aeb12e485511001e7062e64fe4c8050aa7a90d2c5571a1eed0560001be3ddc00055166c1de80010fe) else (if i < 541 then 0x44426d5784b9900022d0000a290000000f1282b3d421a5c7afb543428d217a0003e29dd00006e20003f1dae615900000011687df else (if i < 542 then 0x444289146af2e00000009340004aacefe7ef0584e01e24d7c95b3c4c389eec7ad4819e25df2869407a6d8f5a885000281c000774 else 0x45ba374f4467641d0001110b591a9cf6dbfc0008d630a916cbdf41c8001914e55707a261550aeb3d14a6d03600056f8000000903))))) else (if i < 552 then (if i < 547 then (if i < 545 then (if i < 544 then 0x45ba550ee87a74819e25eec83a0001eb40009018b99989474640469a920000eaa00000012aa789671ae2dc9021600028910d2290 else 0x4cb40a9f1a433439c01d2812f9620ac0617286841d21a4f0680f41d1359a02872726a0ad85ebfd3ba2720f449f93ba20ae444b34) else (if i < 546 then 0x3ddb73cb9c7ad4c420e94f0df43c4a174f5b023434a3c1c1682b4db8dee69304c41ca3b10732074c4a0a90728693c4a0e4f50839 else 0x512373cf5aadd439a26d688b31a0da1a54f2e4b469aaf19ca8d864c2d61e289981759eb553a7ad3d11f800c6e3d3d121a4f44fec)) else (if i < 549 then (if i < 548 then 0x6242070f5b22472328bdb98789580ae40ee8b3145b84511749306711eb519302f4079e25f72aa13d122590babfd6c910e0114774 else 0x891ae4154282b407a4f901f0ae41d2428f130a570601d56887897b49e251362265029e656d0bd71562cb9f689018732009072acc) else (if i < 550 then 0x1f80f5a7a864832590e483958d18ed920dd93ba2555edecb83d12658f13023407abbcee687c5f31dad70288a3d6b335982855 else (if i < 551 then 0x9108001bb4e796389eb52027ad0001dd192e8b741c80002e079c3e5289160d24c3f3acba1c88f7442b520ee8dda3d6bef4ee8670 else 0x6f9ad7c48c9025ac1e8994a08b4823fc12b8c850002cb0ee88b73cc21a4000a7c407a2dce22869571a4052bc82b415a0e9072659)))) else (if i < 557 then (if i < 554 then (if i < 553 then 0x74a3989a509f06e22e2c0000005328000f420004108000fc0b1b5d6255084e0a1480c208000a4e3bc2e640005385ef2624042774 else 0x4d89dcd3c688875b1eb46e87743ba20acc507ad516a041072b3a4cf369230683a3b41b415e48395122404ee89b74808b68fe4ab2) else (if i < 555 then 0x3ba146488a78972e2ff5ccccf100020e400080f44c000114ab1458cbe1987c7897030001e609b73c0acf511c840469bd10bf6872 else (if i < 556 then 0x25b46140008815614fa217e774434b4e0eba7dd45ba89115a00085aa8910560003e79e5c0008730002070ee286748bb29d448000 else 0x84d2cba6d40006ba21c9ac69893c0a2d8f020003c4a238000b063e2a2dd9069010000000fc0b1a5121eb51687ad3d6a185120839))) else (if i < 559 then (if i < 558 then 0x49e4f8955000203ca748b76ee33cd40c935809167d072bdc4369dc8f5a82b00002980009c9415a890f120004ed80000009fd else 0x5898000ee400064aa2dc0009529b822cc00081445b1f811a600068d30f50768985b0adc90e67973d6a40531296445322de3e0000) else (if i < 560 then 0x4c82555ff2d505eaa0b104284e3d69e88b2338c9059f8262e82b407bf4cb24c3900038310067a26273191192b2e469a175ba67a2 else (if i < 561 then 0x41a9e859890e4596bd650389f4516a20516eed892aa1a50749b787528921b27ad71b1eecf2e3624c4b6910d11a78b13800b56789 else 0x1eed1a6595429997dce87ad00020ae07c8b60ad18550e483941c8001c4ed6c5c49e84f509b639922e516f2e43ddba6cf02888)))))) else (if i < 581 then (if i < 571 then (if i < 566 then (if i < 564 then (if i < 563 then 0x880001448c1564922de22c0004c4a3cde32c7d662318920200000020fc000000480a4d0000600272298d750ed64853f64000000 else 0x7e827f4f1278993526d90d10473c021a44eadbd6512b64f008880001e00f3a7a859720ad05685d78522d92688cc4020f89075161) else (if i < 565 then 0x3c4a690e7e78941c877d3928885832d10d5e2159193ca507416c0004f011f69343c0a40511077345b9eed072789708b35cf127a2 else 0x4d9a7dcf4499241cad750fcb3b680b924f448b7440a40559ec8425ac2b52a478968e8000f02000397b964f0110c151ac19851030)) else (if i < 568 then (if i < 567 then 0x9852625f8e77400020e531284145b80010cadbf3d1c42537a7bb434a2c501e77445b86498249337c61f811a68b73fe3335d4890a else 0x30a00000000000003130000000000240536c00000025a13123db48500025c0000000205cee886961c80000000000000b01850873) else (if i < 569 then 0x3e4a2d0f12000000000120200000020e51f64645c4cdfd0e2db80000000fcc7ad288000162103e306000000095a45ba2200008b6 else (if i < 570 then 0x45b1e5d16cc55538a4bc2888b745b1eed02e9010001b9d00691400020e501e55d0001e5d2688045883230f5ac283d6970516c000 else 0x652a0e5d9a7893e0a03c0007745b400017188b4214800008cb195a6a56de6ceef45ca278c6e79e4349b994549b14079e04ee8ee4)))) else (if i < 576 then (if i < 573 then (if i < 572 then 0x1e88000f3d00020ad0d20006951fcc0010280003335ce80000000000000aef4c4a1414c88390002fcd0562736fea0e8001235 else 0x44c0d559fe8a63f4b6657c8eaa803a0ac0007d543920e800083a68200756107a252420ad746f233c09eb4f033548528000a8e7a2) else (if i < 574 then 0x5c904b91588690000002004c993c1ce2dd82d613f4b1c13e887353e38c0000ffe5bbb41532cabb8aa8000ab478900034749e2484 else (if i < 575 then 0xd7bdbd3187e040e003cfee4c15313394f2cc8c2c51c6d0729965afb6392fe77359e00000009016aaac18f447ad54c1ea13c08c9 else 0x28c0000ee741aae4de2224e0001e9cf981812b4ae41c40b7b6f8cd153c6d7165b23612a887348080000000e015ec570000789))) else (if i < 578 then (if i < 577 then 0x807a1ce6967745ec2411b5287347b800158c78951c8988f44dd93c034b5658f3f4adcb1c0007b942e9fb907483940a9e5c19e8d3 else 0x439ba99056774a0a23eded08b73d422c5f64789480a2220bf23c439a56c0048b93d6ba1116e7977c944ca0a27e045da0e8ee8c26) else (if i < 579 then 0x4cda3dcfef2b13fba1c84fed712ce2cb17e683941d20ad816ecd4deb2e91111065a5c4f66b67a25872c69542cb73d6bce137a774 else (if i < 580 then 0x45eaf296053be8371e01a3a2b30002ed1202ded00000014488ad51240fd36a4571108ac930609745bccd12aafa9439b5b17fa954 else 0x61442102c4d1443945614ac6354d21e260928b73c09411856c981334e410568840bba375b2a7744cbbb5d4cc51a590b23cf44000))))) else (if i < 590 then (if i < 585 then (if i < 583 then (if i < 582 then 0x4fea554de0b584f880000000003c1cc324c8d1d43421a21c6a351fca619110e1a00048cc0006e93db33810e6dcf7d620e998a869 else 0x39b2b18000c9800020e504200045b1eb573200043481810728b445b00010e6d864f1b0a116cb4600020481410833d11dd1a8e898) else (if i < 584 then 0x45bbcb89d27893fbc399728a245613c9d814d61439b3d91a702b3ba36240007734850001372ce25881ee55f81c800027f4000839 else 0x64c383264000071f4c700000000003dc1394b1a4d246280008c85ba11b80007e03d41dccee800046626260702bc3c220acf5ab5f)) else (if i < 587 then (if i < 586 then 0x1012bb843e0449391e880007896f0805168c000771800128c8ef4649dd21680008b1b54000083958823691dce933d01ea0000bfb else 0x2f34000e509f03cb909a87f0a880000000000000000ff8f3700021756880000003d5000000000037a65ab3f100024062c88b7) else (if i < 588 then 0x83e9ac8916821935a2dcf44d8c363cb240008b794d000000085d00000016480007f44f48adc00000000000007a6000203d074869 else (if i < 589 then 0x221a7c605685d3c0b0b516e9b63c1b7061e2e79686423097800043f0000fa08b75feb6640000fc54b00011d87b946c22de656901 else 0x3f01e2400290147dcd0d64a86900036415de00000023600000003c544627da90133d9eb4000e0b827b5e944890a0001e05110165)))) else (if i < 595 then (if i < 592 then (if i < 591 then 0x3d6ad690e600078ba891c90e0d53e1af4274d0868ba375a381553b0b56209ee3d72b24056be83a173a221a027743c0ac410388b7 else 0x6bc3ef5602fe24391eb5fa8774410ac41148ac5477207151804e3b9b72d494868614323d4493405254195a10e7d429c1610a5015) else (if i < 593 then 0x23d937d072da29241e0d7a53de61cb24193933a3d382cd16ee3e57180023b67a264aa0e59ba31a4b340d95f341351aa741796c15 else (if i < 594 then 0x11c88900020ac0007a23f72e260ccf7b41d000120285700033740011840000000ad48b73c49e6c0008b7439a72a48481b else 0x42ea2ddab0dda08b2dd10d09ef7f69dc91f689864823ed0e68dd5af9ea257e8cd854b76867200000020e80007a26e18000000000))) else (if i < 597 then (if i < 596 then 0x6a01e8908ec6876a9d5c1c89f721111814207b854ba0e9274b4c41c929e006f52439be5e3aa78b4440bc8f94c28480a2d9620b37 else 0x95820e4d6e78b592c70916c8d33d42475b3c8c73fe0000f12eca00039ac0001d056d80016208dd01621b11f6c6900000004148b7) else (if i < 598 then 0x187a0dd00cb1a479a3ec00100d00030f402600000000010d28c641d1e89048948410a2d0f5b0689fd3279dd2cc4000316cee8d50 else (if i < 599 then 0x49f00000007a28dc3fd10e6c3145bbaa8f44a1100027a1004000571a2f800090100003754f142864b3541074dee00021c907a783 else 0x1d6878145b80011268393d10001008d613c48000dc00004350c4d20217400030e50728a5))))))))))
def slotsAt (i : Nat) := Routing.nthPacked 13 32 slots i
def positives (i : ℕ) : ℕ :=
  (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xf620000e62000056200004620000f520000b520000952000085200006520000f42000084200006420000f320000b320000832000063200005320000f220000b2200006220000522000042200003220000f120000a1200009120000612000051200004120000f0200006020000502 else 0x362000026200001620000e5200002520000e420000d420000a420000942000073200008120000212000020200009f200008f200006f200005f200004f200003f200006e200005e200006d200005d200006c200005b200005920000392000058200004820000f7200006720000572) else (if i < 3 then 0x95f2400f9b2400f682400f912400f812400f41240094124008412400f30240058a140028414002641400a541400854140025414004f214004921400482140025304003f2040000ed20000ba200002a20000f920000a9200009820000682000018200003720000d6200008620000762 else 0x2903000920300003b20000382000015200f4de4004fed4004fad4004f9d400e54d4003fec400e53c400f68b400954a4004fb94002689400168940025894008f294006fb84006fb74003fb7400f6874003687400b637400b537400853740065374005ed44005b73400597340058734)) else (if i < 6 then (if i < 5 then 0x241300025030002303000019200009620000122000090200037f300036f30002093000376300025630001563000f3630007363000126300051630009e53000f953000e95300069530002953000f853000e85300028530009653000265300092530008253000215300020530002913 else 0x294140065414002930400095f300095e3000e5d300095d300026930001693000f593000e593000659300025930004f830002583000f4830003f730003673000956300016530001f230000f230001823000162300095230008523000152300005230005613000261300025130009413) else (if i < 7 then 0x2813000930300d6fe40095fe40049ed400e64d400954d400d689400f589400e549400251940025094006598400259840025684003fb64006f53400f65340019f240056f240016f240085f240065f240064b240064a24001682400951240095024006fb14006fa140069a140026814 else 0xf513000651300064130006f030005f030005603000f503000650300016f300015f300064e300059630001963000e563000f46300094630006d53000e643000964300026430004ed3000e4d3000d9a300028930001293000b68300021830003873000a54300075330009f230008f23))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x3f67400f5374006d4540060354006ed4400620340059b240019b240058b240018b2400630240029a1400f54140005fc3000f5c300065c30005d930006b33000f933000f833000692300059230004623000652300064230006f130005f1300069130005913000491300058130004613 else 0x6f2440068244000f4d300058930005b730003b730005873000f673000b53300085330006f230005f230004f230003f230005823000482300095130008513000f4130008413000f3030059bf400602f40064de4005fed400f54d400f53c400568a40056894005fb740036b740056874) else (if i < 11 then 0x1f530000f53000195300009530001853000125300002530064df400649f400549f400568f400653f400681f400641f400541f400645e400654e40054194004de64005fb64005496400ed46400f5364005f264005b264006ed54006f25400682540068154006ef44006fe440068944 else 0x2920000092000028200002420000232000092200000220004e63000ed630004d63000d463000236300032630006b53000b85300061f300046e30003f630005e63000f563000b5630005263000f6430006243000e63300073f3000de63000db63000e463000926300091630002163)) else (if i < 14 then (if i < 13 then 0x7633000253300006b20000d92000069200004920000f8200009320000a220000b12003b7f400753f40028964001896400387640075364001f26400182640028164002416400289540020954009f254001f254000f2540024154002305400248940025394009530400001f200000f2 else 0x5fb300052930006f830006e830006983000628300052830005763000f4530006453000f15300061530006e430005e4300052430005b3300052330005213000520300964d4002649400095030001f63000386300024630007f530007653000625300025430007f330006f33000f633) else (if i < 15 then 0x4a26400fb734006873400fb6340068924005892400509240068124006412400541240053024006f214005f214006821405623050f632050f53ec505fe3c50f53b750653875056837505f2415059241505824150f542150954215085421505f23050f532050005bf300059f300057f3 else 0x265305036f205000569300095430009533054edf5053b7f505387650fe4d550f2415500085d3000f53300065330005b230046fe40056ed400f64d40065fb400f568400e6544002654400265340046f240036f24004682400f681400f641400689f400689e40054db4005f294004b264)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x25494009541400fda9400063f30003b63009d5e4008d5e40029684001968400156840019654009d544008d544009654400036b3000294300028430005623000519300050930006123000512300050230006213036fec50e653c505fb73505687350f641250f541250265415046f215 else 0x6f2840064184005b944005b934005b914005b9040003f8300026330003623000f613000f8b3000b4a30002683000168300e4d64001685400192540009254000257300053f300053730005363000f2630004163000f253000b253000f73300087330006733000b633000f2130025694) else (if i < 19 then 0x651840058264006b254005de44005a9440056844053fec50fe53c5053fb7505368750fb537506853750f25415054f2150f25305053f205000f6930003683000f6530095ef400259a4002698400169840026944002594400096230009613000f60305fe4d505684a505fb37500653b4 else 0x915f250415f250f26305053620500056730006b230006823006fde40064ed40058694002869400186940059684005986400198640094d54006de44006d544000d5930009f33054dfe50fed5450fb753506875350541f25054192500030930003023056b73505f97350468215006a184)) else (if i < 22 then (if i < 21 then 0x458300089230008623000891300086130005f930005a9300057930005f8300057230005423000532300368b400f4a940085d440025a44006eb84002537400065d300041f300030f3000f2430008243000f2330004123000a213000720300056c30005f240b7f535097f5350916f25 else 0x51264005294400529340094524008452400530940068914000f6d300056d300065b3000f58300f5304005f204000f923000f0230003903000320300e68b400645d400159640084d5400fa9440056414005f304005630400f620400f5204004a9d4004b214004a214000d4f30004593) else (if i < 23 then 0x4152400305240005f73000a1930007093000a183000a1230007023000a9130029464002985400294540009d630009f530009d530008d530009d43003f2940015f24000592400d45f4004a8e4005416400def540068954009b254006f29400568240058914005681400621840052184 else 0x6a2300056830002963000fd5300f2614008261400094d300257940069284005928400562840064284006918400591840069244005924400642940064914006421400f3724009fb540086b5400bf95400bf85400b68540089654009865400986240089614009861400416240089524))) else (if i < 28 then (if i < 26 then (if i < 25 then 0xfd54400f0534006230400632040012684002168400586b4005bf94005bf84005b68400f251400f2504000657300f4194006419400f3094005b764065873505f412505f302509b251508b251505b7f350597f35025360503f2605005b9f4005b8f40058b640058964005b8640004523 else 0xf895400d5494009fb3400968240096814005a184041f2650f241650924155005fde40056de400f5d44002590400f6734005b294006415400592140008963000ed530004d530008a430006813000541300542940053294005f924006f12400f2594005dfe4006e4d400569840057684) else (if i < 27 then 0xbd544009d454000fde3000d543000f12300042130003fb3004edf400fde440003bf300038f30002453005d49400f9b3400f8b340068b34006b8340069824005d4f4005a4f400503f4002306400dfe5400768540059414005841400f2694003f8b40036b8400162840026184000d953 else 0x50f2400541b400fb7540068754854a196654a186f68b926f537026009f26406b8f2506a841500386b40b753f50b753650875365005a1940057094006b124006a12406f2305065320500049b300f5734006573400648140094f24009f414008f4140005d63000d5630016f840015984)) else (if i < 30 then (if i < 29 then 0xb9f340089624006d4e400624140064f24006f4140095824009482408753f509a5f4500f519400f509405f219505f209505f291505f2905041f255030f255000192300018630009153005a4940057394006b824006a81400019f3064f5e500052730051294005029400f75340067534 else 0x826306a189506a1825003fb8400f5944009520400090535f9b736568b73656b873600125940002594009268400b16840091684000f963004f2640825615000f9a3000f8a300fa544000a5630004563007f534007653400f1824001b92400018f3000ad53004182400f7024004d594) else (if i < 31 then 0xf54a150654815005f60400f56040f368b5063fb8500853f400b53640628415009652405b68750fa541500e46d4005d6440059a14069b285069a1850d54a9509fb735005b124005a1248f5b376b658376006a914019f255009f255006582400f418406241550041594000f2930003293 else (if i < 32 then 0x5a1865059ad45048fa6500251840568b2500649240a468550bf6185053f27506a541500f953403f27950030594006b284000b8330008563000685300869140f638b506f3b85005867400869240084614094a185094a155005a464000d94304826150bf412509f412500f618409b2685 else 0xb363000a453000a16300942140008653a41bf26000f5230091f24025841500e5f9400a54f400ed5f40064a540006183005a2140063b74002a95406b753509a16850254915954a12605964150058164653b87606ef4d500b6534))))))
def positivesAt (i : Nat) := Routing.nthPacked 28 32 positives i
def negatives (i : ℕ) : ℕ :=
  (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x58c8000012320000038c800000432000004808000024420000090c8000024120000079080000025200000290800000682000000208000024720000001c8000010320000020c8000002320000040080000080200000080800000882000001048000024820000091480000105200000900800001e6200000018800000c0200000114800000402 else (if i < 2 then 0x3948000012c2000006248000020320000050c800002652000001ac80000085200000014800000ab2000001a8800000662000007948000006520000030c800000a32000007a4800001102000003c080000030200000824800000a9200000024800000a720000019c8000008b2000005948000012520000059080000124200000390800000442 else 0x508800002622000005c0800001602000005bc800001662000004bc80000206200000500800000622000002b8800000b22000002cc800000af2000001bc800001042000005848000024b200000384800000a1200000288800001e12000004c0800000502000009808000006920000043080000188200000714800000cc200000618800001452)) else (if i < 4 then 0x2404c0004841300012400c000156d30000b2b4c0002ce130000b2c0c0002cac30000359cc000406730000b19cc00028e030000b2c4c0001561300005484c0002ca1300009284c000156030000b280c00024a0300012410c00024b13000092c0c00024ad3000092b0c00000ac200000298800000a82000002c4800000a02000004b4800001692 else (if i < 5 then 0x91bcc00020a13000055c4c00014e13000055c0c000156c300005380c0001540300007284c0001641300005404c0001640300005784c0001161300005104c0000ca63000051a8c00014733000034c4c000490d3000051bcc0001531300005488c0000d21300012408c0000d02300008188c0001062300008904c0004901300010404c0000d013 else 0x1522090001c88240014b2090001ac824002682090008ac2240014b0890003ac2240006b08900082c0240008b009000820024000e800900022002400105911000196444000a34110004c9734001325850003c96140010b20900042c624001051110007ac824001e511100001606300005598c00011e13000035bcc0000d2f300009188c00024613))) else (if i < 9 then (if i < 7 then 0x22800500082001400148005000220014000680050005a602400109809000515c440006571100072c9340006b24d00052c8e40006b23900072c8a40026b2090003ac8240000b20900099c8240006720900052c624001c351100028d4440026511100051444400065111000894414001451050003944140006510500081440400085101000848824 else (if i < 8 then 0xe4585000595e640018981d0004260740014861d0001a18740014981d0001a6074001c961d0005258740006961d0009ac024000e35010004a06740014334100098ccf40016333d00050ccf40026901d0008240740016901d0005240740006901d000124074002080290003a00a40020801d0005a00740014801d0001a00740004801d0009a0024 else 0x9900c0001d60300005884c000150030000b244c0002c8d300005734c00014f130000351cc00048a0300005798c0000ccf300008008c0003ca1300012284c00048e1300007204c0002c61300012204c0002c6030000f204c0002c81300003384c0000c41300005100c0001e413000b04c5000515e64001cc4b50002b12d40024c4350007310d4)) else (if i < 10 then 0x55bcc0000d66300009904c0001241300003904c0000a41300000904c0000e4030000b784c00009e1300012184c00048a2300011284c00040a0300002280c0003d61300002284c0003c413000056c8c000150d3000124b4c0000d61300012584c00040a6300012488c0000d22300012480c00028a0300008280c0004921300010484c00025603 else (if i < 11 then 0x99bd0003160f40004503d000114604001e5489000794c24000c398900030e02400009509000015424049044854124012150306829d40750d60500c8b38940892e025024ae1b540928861502244805408592015024b21c5403621c750152c435405481025015204054124016150000c2a0c00020ac30000b6c8c0000d2b30000b198c00011723 else 0x2721050004c8404001c51b1000795264000c37b9000249cd4000887350003c0644000ec1910001ad254000ab8910002ae034000a83850002c909400008215000020e14000098c9000024e1400002385000114814000ab5050002ace140000b38500091481400043205000110604002433a10009106040024548900040e62400103809000028e14)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x858ad000325e040006c2a10009ba454002727150009bdc540014b40d00052ce340026b7950009ac6540026b7990001ade640014b30d00052ca340014b33d000514cf4002637990009bd6540014658d00060dc84000031190004a0ac4001262810002142b4000850890001940b400065009000180a64001250ad0009c845400272101000520434 else (if i < 14 then 0x1704110005b9044000a91b90002a46f4000a34890004a8a04001075810004a0b0400128281000488a04000055a8c0000d7330000983cc0000cd330000b2a4c0002ca630000b1bcc0004127300007280c0004ca430000f290c00048a4300004588c0001102300003588c0002860300005940c0000d07300007900c0001651300005144c00015f13 else 0x150038541249041502564105412590415021641054075904150496010540858041503d6410540958c4050254310140858c40502143101411288815048a2205407288815048a200541228860503ca22054004264440010990d0001960a40007028900042560400049901000424404001090810004264040010b9010001c0a64000a34c900028d2b4)) else (if i < 16 then 0xb04010000c1004000b02010009402040012a2ad00084c6b4002482890001960640006562100028d2f4001ca6150002a4734000a91ad00021c6b4000a91c9000128054000a9189000495404001254410004950c400125401000494cc4000602a100b2bd2650492c3b5405430ed502c6683d411480e1504920385412480415048a700540b400e15 else (if i < 17 then 0x2057990005954640012333d0002a0814000a80050002ac81400000934800001872000007ac800000b02000004ac800000612000004488000020220000033c800000022000053b4c000150c300005504c0001661300013280c00021613000702bd0001acaf4000a34b10009410c4001ca6210002a4684000a919900028d204000a9185000941004 else 0x5208c0000c82300005908c000156230000828cc00020a430000b290c00215b240012543500049561400112485000495014001251050001ae0f4000b04990002ad264002498010001a60f4000ab0050002a8604000a818100092402400069009000924014000680090005966f40024598900058d4640012350900040d42400145101000594414))) else (if i < 21 then (if i < 19 then 0x12a1ad00084ca94000a333d000195e64000a96210002a4024000a330100028d00400250481000141204000e5111000020ad30000e614c0003dc530000e794c00019e530000f594c000196330000b30cc0000a45300002094c0004845300001114c00009e5300002014c0003cc530000f114c0000045300005988c0002600300008900c0002e003 else (if i < 20 then 0x5198c00024a6300009288c00010a1300003280c0004ca2300005748c000164e300005408e4802542662c92735a4802ce168a00b385a48028e169200938592510c8162a40a385a480114262a4083858a9008e1600013794c00028c3300004024c0001c4530000b114c0004009300013114c0001008300003020c0028d0c4001ca195000941234 else 0x2dcc21d405824cf500d3079940558c02501543009403795265014c383d40502542501c45205405590225014085094081ac40500004484c0000121300000404c0002001300005330c000158630000b794c0004844300012100c0001402300005300c0002e4130000b004c0002ccf300005110c000142b30000502cc0004caf3000032bcc00028663)) else (if i < 22 then 0x288c072b88d5020ae1b140b4b4f15020a220540828860500cb04994032ad26500e057994035954650146983d40548d0250152333d4051a4025015235094092a8605025451014092a0605024a808140b9c48d502e481b14093840b5024e10094083840b5020e100940b73492502dcc24940b73491502dcd22140b73487502dcd19d40b730685 else (if i < 23 then 0x1091cc00042413002130090002a48740012538d000494e0400130081000448e040005238100042ce040010238100020c204001651110002c8824000af2090002a06d40024b805000916004000b218100042c60400245101000914414001e510500002caf3000062bcc0004120300002480c0000520300003400c000050030000b288c00004a23 else 0x14598900021662400065989000515624000e548900021522400165385000414e1400100385000580e1400120385000201424000a683d00028a0f40012053d0004804f400066809000199e24001205090002814240000e914c0002d033000655990001aca64000a338900000d46300008180c00024803000032a4c0000ca1300010908c00042483))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 0x6533d00028de64000a35990002a4404002032990004946f400065489000414024001491810004246040012500900b195cc50154b205405388815048e98854059ac8150162b2054053ac815014e82054008166f4001259bd0005946f40012351900058ca64000e98010003a4a04000892810009a240400228901000522404000e89010003a0604 else (if i < 26 then 0x140a3094004aa454000707150001bd654000a658d00058a4540012291500000881300000104c000104130000b214c0002c6530000b28cc00014063000ab5190001accf400249385000594814000a81050002ac4140011210100040c404001251010007164440016589100058ce440016981d000424014001680050004a00140024b209000414414 else 0x9014c0001669300005998c0000c483000081c8c00920a1400089189000915014001884b50006110d400120585000401614000805850001856040006b0810005c88d4001682290001b50440006a4110001952f4000a38190002a540400149281000424a04001251890122396d502cb179140b01d2150080748540b01d01502c874054051400f5)) else (if i < 28 then 0x1a62181406808605019e2181400000a13000669b9000595414000689890004826f4000669890082b88d50156410540b28881500003798c0002de4300012494c0001512300005088c00014cf30000513cc00015e2300005308c0000ccb300005980c0001663300009814c000166b3000058acc00014493000055a4c0002c25300009214c0002c053 else (if i < 29 then 0x2d0201d4122c4445049712094124c48250493100940f2c444503d712094002ac614000a81850032bd26500caa499403621ca50146683d4054814250256373140890e0050216380140890c405030682a540028d214002504050069b86c5000e1425400385625000e1409400508e95000e14a1400508815022621814005092650026f4894069886f5 else 0x244524940941412502505249409414725025052454000349230000d590c0001d63300007590c000214330000b480c00000223000000acc0002d00300002400c0042c8d4001659110005a40140017008100058c2040010369100041440428d2683d8a349d8d64a0a49459282825164a0a394180b2a9e9502c733414124c407502e42381405410075))) else (if i < 33 then (if i < 31 then 0xa21bd0002880f4000a21810002bd224000a0489000280c248c9005098f240142688d005098e34014261c90038594b2888161aca2205a6559041642ca22059eb28881600004884c6463527641e51291909900a1649ca4945928282416488a09058006110a40010200500042c014001322350005a06c40006d4250002ae514000451bd00078d264 else (if i < 32 then 0x10a18100041ca0400102281000291624000a4409000588a44000812ad000180ab400cd05cd4057a56a5014e094540511251501440945405111f150024b20500042c814001eb205000424814000ac425000931284001c81b10004ac6540020b28d0002a1834002404a1000901224002405890007aca64000cb1bd000148a1400052281000120a04 else 0x2e7021d40b736125025cd84940002081300008184c009116140024448500079161400e0c2c9403800b3500ca462141280903502e0240d409520ae50212758d409518b35025412ad411384ab5001854350000452140000b485000144a1400069581000248e14000875850001a16040001248500a124e050284838140a3ac445028ab111408514825)) else (if i < 34 then 0x1030050002a4f14000a91050002a4e1400004594c0000d65300005590c000156330000b200c00495024001092850004a24140000000480848c8d502123205400141e540004079500010c054001e911500002d013002453850009150040284901d40a12007504e4201d40a59c44504e2b20940a59444500c0511140520c20502d4724540b51c8d5 else (if i < 35 then 0x206b38541241262502cb27354092c9cd51954f4998a399a0f62a66050992574c8d6495d31b1925808606000a81010002bc4140017391500044e454001734150003a420400262901000886404001481010003a0204001c56c90003942240016808100058de64000f20ad00041422401d2b08140728d22501d0a08140742c20501d28081400594014 else 0x1732910005cca34000a99450002adf140000382cc000149230000523cc000148b300251291000900a44001f1291000292514000a0945000291f14001654050a34a0e0628d2810192a28c826000a45850005a86140006458500028d6f40008358100002ce0300008380c00024e03000655bd0081a80b50106102d405490405024a7009409288e15)))) else (if i < 42 then (if i < 39 then (if i < 37 then 0x70a500011025400010380c0002043300010498c000284030000e690c00028e430001240cc000204030012728100041e44400107901000026013000a91450002ac514000a22050002bcc24000833ad0009bc45400248581000921204000a940100811481502c452054093c8015001654c5000915714001054c5000795714001305850005a8654 else (if i < 38 then 0x1624110002ade64000ab98500073644400224595000385604021528014084ca005021728014085c8805048a48014059408150164720540591c01501642205400008c330000f024c002c9c94000ae9110002ba434049301054122c0815015038854004492040012a2bd00084c664000a40ad000428434000d058d000010a84000070a1000028494 else 0xa40cc000208d300009884c00015b1300012690c00048e430001238cc00009033000054bcc000160f300003818c0000d26300012590c0002c203024e518140002e453000122b8c000186b300002200c0003d253025cd2494051a4d0500cb07a54092a8435000524110000c90240017240500092cad4002492b500040a40400242411000809044)) else (if i < 40 then 0xa9381000920e040296410540a28881504d6410540040cac40006a721000431c34002092a1000624a8400103615000032493000036a0c0000dc8300e0b7994129a44050152b33d4129ac40502dc46c940059641400165401000595e1400005188c00015203001000ad0001ac0140008b0810005c9a34015233814092a8625000084b0c0000d0c3 else (if i < 41 then 0x490a01d40b2a84450010728d0001910a40012e1b10002c9d34000aa74d0002c9ca4022493814092a0e0500162911000589e44000a65bd0001bd664000a4789000504ab40000858cc0003d643001e5989000384a94000af5990000124b30000092cc00011eb300000924c00024af300003288c0049a0340020f48d00050865400142185000022433 else 0x6582500028d30400249181000280464000a678112559c0164950700591251c0164492700580941ca35000654a90004947040011280d000924a0402cf120540b3c4015028430114030284750004379500b2a926500002080c00920e140008548500019600400132405000814604000ab9bd0001ad464000b29890000204430000b910c1244c075))) else (if i < 45 then (if i < 43 then 0x206038540351a0f500142015000988c340020f31500004561300010580c000157239226a105a4801c336920070a9a4802847600068509000190224000403a50002a50140010228500002e4030000b2c8c008a4e04000af8ad0005be2540010524900092c8d40016f29100059c0140224b01d409288075049002094001a0ad40010008900022ce04 else (if i < 44 then 0x12513d000195e24001229052489c44164494710594b11c816000051acc0000cab300008580c002a1cd4000a8731000415624000c51bd1282ca246000ab24500029c41402de4105405788815001eb28500044922400245585000795614044e98014054a0605010e8181400020253010ea58140944a01502d4720140029d304000a44c10005a4054 else 0x14e140140092c4540010b10d0001240f4001e3309000040663000702ad0005a8014000e142d4005a86440006102d000014523015670a540541c295000a2785000010e84000113a50005a4a040146c43540e60d045000123ad000485604001015810006ac9240008f2ad000288c04000af0190002a6414028620054003c0454000c5781000014464)) else (if i < 46 then 0xa4d6a29041600010194c00024a33000000a0c005a866400003434c0004802300012580c002b10d4001c341100e6ac925204a21818e14814260152b99940382d4f5022470ad4092b9a850496780140819d425000b15850002a567400005020c002ac6640224b00540822c01500165885009944a4501e512914004a2404028e12ad405385605 else (if i < 47 then 0x247581000404454002002ad0054ace050016a40d0004a0ad4000a74010002a60840152a5894001954240024111500892e005002492890004a8024000cf10d0061cc4f500c80921400808c340012f1150002ae21404a6821d40030e0f4025125cd409449615002494010000a5004000659c100028d49400005024c0050a034000609ad0000002a3 else 0x15233001e5245142380286029651a540004a0030008928900050a014000605a90124a0015029693814a951d6260149002d4004388d40010220500029c0140000d2acc00734b140146910540342960542492095800020453515641458004156144944300580838820500cab525568288816001219150001aca94))))))
def negativesAt (i : Nat) := Routing.nthPacked 34 32 negatives i
def receipts (i : ℕ) : ℕ :=
  (if i < 51 then (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x2c0200001001c0002a01c000100180001001400028014000260140002401400022014000200140001e0140001c0140001a014000180140000001400016014000140100000201000012010000000100001000c0000e00c0000c00c0000200c0000a00c0000000c00008008000060040000400400000004000020000000000000 else (if i < 2 then 0x560300005403000052030000500300004e03000022030000480300003603000000030000160300004c02c0004a02c0004802c0000202c0004602c0004402c0004202c0004002c0003e02c0003c02c0003a02c0003802c0001202c0003602c0000002c0000e0280003402800032028000300280000a0280002e0240000e02000 else 0x200700007406c0006c0680004c064000720600006a05c0000e0580000e05400028050000200500006604c0004a04c0007004c0006404c0006e04c0006c04800060048000600440006a040000080400006804000066040000640400006204000060040000380400003803c0005e038000480340005c0300005a0300005803000)) else (if i < 4 then 0xb8000660b40007a0b00008c0b0000860ac0008a0a8000880a8000860a4000840a0000820a00004a09c0008009c0004c0980004a0980007e09800046098000440980004209800040098000460940003e0900000e08c00008088000080840004a0800003e0800005607c0007c0780007a078000780740003e0740007607400 else (if i < 5 then 0x960d0010300d00109a0d0010980d0010120d00102e00001046000010960cc010940cc010300c80000a0c4000920c0000900c0000560c00008c0c0000520c0000000c0000920bc000900bc000740bc0007e0bc000440bc0003c0bc0008e0bc0000e0b80007e0b8000020b8000340b8000440b8000320b8000300b80000a0b800 else 0x6a05c0106805c010ac05c010a60ec010960ec010a8058010a80e8010aa0e8010a80e4010a80e0010a80dc0102805001020050010a604c010a404c010a40d8010a20d8010680d80106a04001068040010360300109602c0109c0180109c0d40101a0140103401001046010010a00100109e0100101a0100109c0d00106c0d001))) else (if i < 9 then (if i < 7 then 0x9207c010b207c0105607c010b007c0103607c0107c0780107a0780108a108010921040107c1040108e104010ae104010361040101a104010001040109210001076074010200700101a07001018070010680fc010360f80101a0f4010000f4010a606c010a406c0109606c010aa0f00104c0640104606401072060010ac06001 else (if i < 8 then 0x98140020c4140020a813c0209813c020a8138020c413802096134020a413002096130020c4130020920c00107a0b0010c212c010be1280106c124010c012001030120010be11c01046098010420980109e0980109a098010bc118010ba11401092114010b81140103e090010b809001072110010b610c010a410c010b410c01 else 0x461840203e1800204617c020c017802050174020301700200a16c0200e1680204a1680207e168020021680203416802046168020301680200a1680200e1640200e1600206615c0204a15c0200215c0202e15c0204615c0203e158020a815402050150020c814c020721480202814802096144020a8140020c61400206c14002)) else (if i < 10 then 0xd00e8030ce0e80300e1e8020a81e4020a81e0020a81dc020aa1d8020a41d4020cc1d4020aa1d0020ca1d0020561cc0204c1c8020a81c4020501c0020241bc020961b8020c61b4020921b0020921ac020a41a80206c1a8020561a4020681a0020ca19c0206c198020ca1980207219402068194020721900208618c0204a18802 else (if i < 11 then 0xfc0f4030fa0f4030e606c030d406c030d206c030d00f0030e6064030d4064030f8064030f6064030d0064030f4064030f2060030d2060030f0060030da060030ee05c030ec05c030ea05c030e805c030e60ec030d40ec030e40ec030e20ec030e00ec030de0ec030dc0ec030da0ec030d80ec030d61ec030d4058030d205803 else 0x126204040e4204040e4200040e41fc041241fc041221fc040e01f8041200b40311e1f40311c1f00311407c0311a07c0311810803108074030d6070031160fc031140f8031120f8030e20f8031100f8030de0f8030d80f8030d60f40310e0f40310c0f40310a0f4031080f4031060f4031040f4031020f4031000f4030fe0f403)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x148258041462540414425404142250041402500410a24c0413e2480413e2440413c2400410c23c040f62380413a234040f8230040ee22c040e422804138228040dc228041322280413622404134220040dc21c0413221c040ea21804130214040e02100412e210040da20c0412c208040e42080412a20804128208040dc20804 else (if i < 14 then 0x1860ec051840ec051820ec051801ec0517e1ec0517c1ec0517a1ec051781ec051761ec051741ec051721ec051701ec0516e1ec0516c1ec0516a1ec051681ec051661ec051641ec05162058051600580515e0500515c2680515a2680515826805156018051540d4051520d0051502640514e0cc0514a2600414c25c0414a25c04 else 0x1be0f4051bc0f4051ba0f4051b80f4051b60f4051b406c051b206c051b00f0051ae0f0051ac064051aa064051a8064051a6064051a4064051a20640517a064051a0064051780640519e0640519c0640519a0640516c0640517a060051980600519605c0519405c051920ec051900ec0518e0ec0518c0ec0518a0ec051880ec05)) else (if i < 16 then 0x1b207c051f6108051f4108051f226c051f026c051ee26c051ec26c051ea26c051e826c0516c26c051e6074051e4070051e20fc051e00fc051de0fc051dc0fc051da0f8051d80f8051d60f8051d40f8051d20f8051d00f8051ce0f4051cc0f4051ca0f4051c80f4051c60f4051c40f4051c20f4051c00f4051680f4051660f405 else (if i < 17 then 0xe029006216290062142900610c28c0621228806210288061222840620e2840620c2800620c27c0612c27c060e427806122278061262740620a0c0052080b4052060b0052040b0052020a8052000a8051fe09805158270051fe270051fc10c051fa07c051f207c051f807c051f007c051ee07c051ec07c051ea07c051b407c05 else 0x2362f0062342ec062322e8062322e4062122e0062102e0062202dc0613a2d8062302d8060f82d40622e2d0061222cc0620e2cc0622c2c80620e2c4061282c00622a2bc0614a2bc062282b8060ea2b4062262b0062222ac062242a8062222a4062202a00621429c0621e29c0621c29c062182980621a294062142940621829406))) else (if i < 21 then (if i < 19 then 0x24a32c070e017c0712e17c070da32807248324072463200724631c0724431807242318070e0314070e03100723e30c0724030c0723e3080723e304071003000712c2fc0712a2fc0712a15007122150072381500723c2f80712c1440723a144070e41440712a14407138144070dc14407238144071262f407126134070e413407 else (if i < 20 then 0x25e2740825c27408256374070f63700725a36c07258368072581d80725836407256360072541c0072521bc0713a35c070e41b8071381b8070f8358070e4354070e4350072401b00723c34c070dc348070dc3440714a1a8071461a0071441a00714c3400725033c0713e338072443340724c3300724e32c0724c32c0724432c07 else 0x2782ac082762ac082742ac082722ac0823e2ac081282ac082702ac0826e2a8081262a8081482a80826c2a8080e42a8081242a8081222a80825e37c0826a37c082522800826827c0822227c0826627c0813c27c0812e27c0825e27c080fc27c0822c27c0826427c080da27c0824627c0826227c0826037808224274080e027408)) else (if i < 23 then (if i < 22 then 0x2a03cc0929e3c80929c2500929a24c0929824c092963c4092963c0092943bc092923b8092923b4092903b00928e3b00928c2a00928a3ac082883a8082863a40825e3a00827439c080e025808284398080da394082823900828038c0827e388081463880827c388080e438408124384080dc3800827a2ac0820c2ac0812c2ac08 else 0x2d840c0a2d64080a2d44080a2d24080a2d04080a2b84040a2ce28c0a2cc28c0a2ca4000a2c84000a2c63fc0a2c43f80a2c23f80a2c03f40a2be3f00a2bc3f00a2ae3f00a2ba3ec0a2b83ec0a2b83e80a2b63e40a2b43e40a2b23e00a2b03e00a2ae3e00a2ac3e00a2a83dc092aa3d8092a83d8092a63d4092a42d0092a23d009) else (if i < 24 then 0x2fc1440b2fa4480a2f84440a2f64400a2f443c0a2f243c0a2f02d00a2ee2d00a2ec4380a2ea4340a2e84300a2d242c0a2e042c0a2da42c0a2d64280a2d44280a2d24280a2e64280a2e04280a2e44240a2c04200a2e241c0a2e041c0a2da41c0a2de4180a2dc4180a2d84140a2b84140a2d24100a2da4100a2d440c0a2d240c0a else 0x3364980b3344940b3324900b33048c0b32e4880b32c4880b32a1a80b3284840b3264800b3244800b3221a00b3201a00b31e47c0b31c4780b31a1900b3184740b3164700b31446c0b3124680b3104640b3104600b30e4600b30c45c0b30c4580b30a4580b3084540b3064500b30444c0b2fe44c0b30244c0b3002f80b2fe1440b))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then 0x3564c80c3542ac0c3562a80c3524280c34e4c40c3544c00c3542a40c35240c0c35040c0c34e4040c2144bc0c2184b80c34c3f80c3422840c3444b40c3424b40c34a4b40c12c4b40c1284b40c12c2800c1284b00c3483f40c3463f40c34427c0c3422780c3404ac0c3424ac0c3402740c33e4a80b33c4a40b33a4a00b33849c0b else (if i < 27 then 0x37651c0d3185180d3745140d3745100d37250c0d3145080d3145040d3705000d3145000d36e4fc0d36e4f80d36c4f80d3444f40c34e4f00c3422cc0c36a2bc0c36a4ec0c36a4e80c3684e40c1464e40c3683900c3664e00c3642b80c3624dc0c3604dc0c35e4d80c35c4d40c35a4d40c3584d00c3544cc0c2224cc0c22c4cc0c else 0x3a25680e3a05680e39e5680e39c5680e39a5640e3965600d39655c0d3985580d3965580d3945540d3845500d3925500d38854c0d38e54c0d39054c0d38c54c0d3885480d38e5480d38c5480d38a5480d3885440d33a5400d33a53c0d3865380d3841900d3825340d3805300d37e52c0d37c52c0d37a5280d3785240d3765200d)) else (if i < 29 then 0x36e5a00f3d459c0f3d241c0f3d05980e3ce5940e3ce5900e3cc58c0e3ca2440e3c85880e3c62400e3c42400e3c22400e3c05840e3c05800e3be5800e3bc57c0e39a5780e3ba2280e3b42280e3b85740e3b65740e3b45740e3b25740e3b05740e3a85740e3ae5700e3a856c0e3ac2140e3aa2140e3a82b00e3a62b00e3a42100e else (if i < 30 then 0x4045cc104042401040258010400580103fe580103fc580103fa580103f8580103f65c8103f45c4103f2568103f025c0f3885c00f3ee5bc0f33a3d40f3ec5b80f3ea5b40f3e85b00f37a3c80f3e65ac0f3e42b40f3de2500f3e23c40f3782480f3e05a80f3765a80f3762400f3de5800f3dc2140f3da5a40f3d83b80f3d63b00f else 0x416060112225f01113c5f0112465f0112245ec110e05ec1123a5e8110e45e81127a2681112c26811128268111265e4111485e4110e45e411414018114140d0112220d01113c0d01122c0d011260264112600cc112240cc110e00cc112160cc11412598104105981040e5e01040c5dc1040a5d8104085d410406244104065d010))) else (if i < 34 then (if i < 32 then 0xdc618132386181341861413126614130e461413258368122581d8120e41b812122610120e460c120e4350120e017c120e0310121003001212a150121221501212a14412138144122381441212660812126134120e41341220c6041112c6041123e6041112660011148600112665fc110e05fc1126e5f81126c5f8110e05f411 else (if i < 33 then 0x23827c1420e27c141222781412237814126274140e4274141222741414c6541314a654133606501325464c1324464813146644131446441335e6401324463c1322263c1326a63c13244638131006341312a630130e462c1312a62c130e4628130e06241312e62413222620130e06201322461c130e46181341a6181312a61813 else 0x4865c150540301508c03015050030154280301504802c1504602c1509602c15048028154266581542601c150b80d415424014150b60081542200815036008150ac000154200001541e3a81441c3a8140e43a0142202dc141222cc1420e2cc1420e2c4142522ac142602a8142162a81421429c1412a27c1413827c1412227c14)) else (if i < 36 then (if i < 35 then 0x43a680161de67c1643a67c1643467816434284164382841643628416434278160a80b81504e0b01508c674150c61201506c120154326701543066c1504e66c1542466c1504609815424098150346681542e0941542c664150b0084150cc0781506404c15046660150680401503c040150600401506003c150540381542a65c15 else 0x45a2c4164602bc164642b81645c2b81645c5b8164625b8164605b81645e6a41645c6a01645c2541645a250164582501645669c164525a81645424016452240164502401644e23c164365801644c6981644a57c1644869416446214164442b0164402101644269016440568164405641643468c1643c6881643e6841643c68416) else (if i < 37 then 0x10c6d0194766cc194746c8192465a0194726c4194746c4190da6c4192466c4194726c0194726bc194726b8194726b41947036c1846e3681846e6b01846c6ac1846a32c184682fc1846815018466150183d6150182302d8171222cc1721429c17214294172142901712c28417122284171226a81712627817122278174342cc16 else 0x4987281a4967281a4967241a48e7201a49471c1a4927181a4887141a4907101a48e7101a48c70c1a48a70c1a48870c1a47870819112708194787041927e700194866fc191126fc190e06f8194846f4190d86f4190d26f0194826ec190d86ec194806e8190da6e8190da6e41927c6e01947e6dc1947c6d81947a6d4194786d419)))) else (if i < 44 then (if i < 41 then (if i < 39 then 0xe07581c13c7581c12e7581c2467581c2247541c0e07541c1427501c27a7501c0e474c1c27a7481c48c73c1b4a67381b49a72c1b48e7281b48e7201b49471c1b4887141b4907101b48e7101b4907441b48e7441b48c7401b48a70c1b48870c1b4a473c1a48c73c1a4a27381a4a07381a49e7341a48c7341a49c7301a49a72c1a else (if i < 40 then 0x4ba1a01d4b847c1d4b67b01d4b47ac1d4b47a81d4b07a41d4b27a01d4b079c1d4ae7981d4ae7941d4ac7941d4aa1441d14e1341d0e07901c0e678c1c4a87881c0e47841c14a4781c1461901c2387801c23877c1c3607781c35e7741c13e7741c2507701c0e076c1c0e07681c0e07641c13c7601c13c75c1c24675c1c2227581c else 0x4787d8204ee7d8204ec3dc1f4e23dc1f4ea7d41f4e82dc1f4e62dc1f4e42dc1f4e22dc1f4e02501f4de2141f4dc2b01f4da3b01f4d83b01f4d67d01e4d47cc1e4cc4d41e4d24d41e4ca4d01e4d04d01e4ce7c81e4cc42c1e4ca4281e4ca4c41e4c84101e4c63f41e4c47c41d4c27c01d4c07bc1d4be7b81d4ac1cc1d4bc7b41d)) else (if i < 42 then 0x680fc220500f8220360f8220240f42201a0f4220a606c2204606422072060220460ec220440ec220960ec220360ec220a8058220460dc225042bc2114a4e82114639021502390215002b8214fe2b8214fc678214fa678214f64c8214f82ac214f62ac214f42842112827c214f27e82027e7e42027c7e0204f07dc2047a7d820 else (if i < 43 then 0x51a8142549a8102524a80c2549480825518808255168082551480425238800255147fc255127f8255106042427a604242746042426e6002413c5f0242465f0245102682426e5e4240ea7f42350e2dc2350c2b82350a7f02350a7ec2350a67823508428230e4428235064c42310a3f8230fc284230a40b42208a1082202807022 else 0x53883c275363b02753468827534684275326802753267c27530838275302a02752e2942752c2002752a288275283f8272146f826124834261248302652442c2652642826524428261224282652482c261248282652682826524828261228282612482426122824265224102622041026522820265208202651e81c2551c81825))) else (if i < 47 then (if i < 45 then 0x56624829566244295645a82956424029562580295602142955e6902955c3b02955a3b0295588682855686428554860285528602855085c2854e85c2854e8582854e8542854c8502854a850285488502854685028544850285428502854084c2853e8482853c25c2753c8442753c2b82753a5b82752c228275362142752c84027 else (if i < 46 then 0xe487c2b0e460c2b24432c2b0e017c2b2443182b12a1502b12a8782b0e41442b12a1442b1381442b1266082b0e41342b57c1d82a57a1d82a5788742a3d01a82a3ca1a02a3a21442a5761442a3a01442a5741442a39a1342a57225c2957025c2956e8702956c8702956a5b82956a86c2956a254295622502956269c2956869c29 else 0x1262782d0e42782d1222782d5048b02c58e8b02c5908ac2c58e8ac2c5008a82c58c8a42c58a8a42c5888a42c5885882c5845842c5868a02c5848a02c4f489c2c58089c2c57e89c2c5828982c22a8942c5028902c22888c2c4fe8882c1228282c1228242c2688842c5808842c57e8842c2208202c5208202c0e41b82b0e48802b)) else (if i < 49 then (if i < 48 then 0x5ac8c82f5aa8c82f5a88c82f5a668c2f5a66782f30c4c42f5a42842f5a22782f1fc6502e5a08c42e1de6402e59e63c2e45063c2e59c63c2e4366302e59a6302e5988c02e5946202e5966202e59261c2e5948bc2e5928b82e0e42cc2d1222cc2d1228b42d2222a42d0e029c2d21429c2d0e02902d2142902d12a2842d1222842d else 0x4848fc315ca8f8314728f4314844fc315c84fc314728f0314728ec314728e8314823dc30120844301168e4301162bc3027c2b8301202b8300d88e0300d8678301208dc305c62a0305c42a0305c08d8305c28d8305c0288305be288305bc2883047a284305ba8d42f5b88d02f5b63982f5b48cc2f5b28cc2f5b08c82f5ae8c82f) else (if i < 50 then 0x5e0910345de3e8345dc3e8345da3e8345d83e8345d690c334a2738335d49083351a9043349a72c3349872833490710333f025c325d225c32384870325d0870323ec5b8323ec254323de250323de69c3237824832378244323765a8325ce5a832376240325ce240323de580323dc21432374690323d63b0325ca548315cc90031 else 0x61a91c366180b4356160b43561410c356120fc356100fc3560e0f83560c0f83560a0f8356080f4356060f4356040f4356020f4356000f4355fe0ec355fc0ec355fa0ec355f80ec355f60ec355f40ec355ec918345f229c345f029c345ec29c345ee29c345ea8d8345ec914345ea914345e828c345e6910345e4910345e291034)))))) else (if i < 76 then (if i < 63 then (if i < 57 then (if i < 54 then (if i < 52 then 0x6424bc391564bc3915228439640284391506a83914e2783963e25c3863e2b83863c5b83863a5b8386382503862a214386366843863468038632838386322a0386302a03862e4203862c41c3838a41c3862a288383444b4373404ac376289303662692c3662492836622924366203483661c3483661a9203661e91c3661c91c36 else (if i < 53 then 0x6586143c6569803b65497c3b4b49783b6529743b6509703b64e96c3b64c9683b0aa9643a0aa9603a06c95c3a0689583a0a49543a06c9543a0689503a09694c3a0969483a0a49443a0969443a0969403a64a93c396482e0396462dc391ba2dc396442dc391882cc391e0938391de2b8391fc2b8391b4934391b29343918868c39 else 0x1228243e1249903e66c9903e2204103e51e81c3d51c8183d51a8143d66a8143d66898c3d5909883d51a9883d4729883d49a8103d6668103d24a80c3d5148043d2388003d2389843d20e9843d6647fc3d5147fc3d5127f83d6626543c6606443c65e6383c2e66303c65862c3c65c6243c65c6203c65c61c3c6586183c65a6183c)) else (if i < 55 then 0x63467c41632838416924204169041c4168e2884168c9b44068a9b040688918406869184068491440682280406809104067e3e84067c9ac3f67a9a83f6789a43f6769a03f67499c3f67299c3f6749983f6729983f2146f83e6706f83e1249943e66c9943e5264283e5244283e1224283e66c4283e2104283e66e4283e1228283e else (if i < 56 then 0x5d225c433ec254433de250436b22504337824843378244436b4240433de580436b2580433dc214436b0208433d63b0436ae9e0426ac9dc426a69d8426aa9d4426a89d0426a69d0426a49cc426a485c426a29c8426a29c4426a09c04269e9c04269c9bc4269a9b84269825c416965b8416942504168e214416366844163468041 else 0x4625b84545c2544543425045434228454342044543e6844543a6804543a67c454528384544029c4544029445440290456d49ec446d0680446d2680446d07d0446ce4d4446c24d4446cc4d0446ca4d0446bc4d0446c89e8446c67c8446c4428446c29e4446c04c4446be4c4446bc838446ba838446b83f8446b63f4443f025c43))) else (if i < 60 then (if i < 58 then 0x5dc3e8485da3e8486ec1d8476ea17c476eaa0c476e814447576144473a01444739a134476e8134476dc960466e69504666aa08466e4a0446244a00460fc9fc466e29f8466e094c466de948466dc9f4466dc944466da944466d6944465149444620e944466d8940466d694046514940465149f04646225c4545c844454348b445 else (if i < 59 then 0x22a2bc4a2282b84a21429c4a2142944a2142904a1222844a1222784a278a3049272a3049148a2c49266a28496f8a28496f8a2449224a2049278a1c4914899049222a1849224a14496f6a10485ee918486f429c485f229c485ec29c485ee29c485ea8d8485ec914485ea914486f228c485e828c486f0910486ee3e8485de3e848 else 0x7242504d3c024c4d7222184d7202b04d71e2b04d71c2b04d71a6cc4d3ec25c4c3ec8444c3ec2b84c3f05b84c3d669c4c3de2144c3de3b04c7182a04c3de2884c7162884c7144404b71242c4b7104284b70e4284b70c4204b70a4184b7083f84b7063f84b7043f04b7023f04b7003e04b6fe3e04b6fc3e04b6fa3e04b1222cc4a)) else (if i < 61 then 0x73a574507325705073c5685073a56850738568507365685073456450732564507301b84f45a1b84f43487c4f434a384f45032c4f44017c4f4543184f4503184f4361504f4341444f4381444f72e1444f4361444f4341344f5ee9184e5ec29c4e5ee29c4e5ec4bc4e6f09104e6ee3e84e72c25c4d72a25c4d728a344d7265b84d else (if i < 62 then 0xf8a68530e4a68530e4a64530e4a60530dca5c530e0a58530e0a54530e0a5053760364521fca4c5275ea485275c1c0526461bc5275a9285275892452756a4452594a4052640a4052596a4052754a40527521b051750a3c5174e1405174c1405174a1405174859850746244507442405073e58450742584507405805073e58050 else 0x77aa90577761405777aa8c5777ea8c57778a8c5777ca8c5777aa8857778a8857776a8857774a84567722d4567702d05676ea805676ca7c56766a785676aa745658aa745657e2985676829856766a7056764a6c56762a6c567624b05666c4285566c8285566c824551222cc542222a45421429c54214290541222845412227854)))) else (if i < 69 then (if i < 66 then (if i < 64 then 0x4482445c44a5685c79cab85b750a3c5b79a1685b7981685b7961405b7941405b7921405b790ab45a78c6485a78e6485a78eab05a78c6385a6a09c05a78a9c05a788aac5a7869bc5a784aa85a2ccaa459782aa0592b8aa0592b8a9c592f8a9859780a98592b6a94590a41a8580681a0580461845803017058096134580a413058 else (if i < 65 then 0xa41a8600681a060096134600a4130607b20f45f7b00f45f7ae0f45f7ac0f45f7aa0f45f7a80ec5f7a60ec5f7a40ec5f7a20d05f7a00cc5f1382e05e2102e05e1222cc5e2222a45e2142905e1222785e23aac85d79eac85d0e4ac85d122ac85d126ac45d148ac45d122ac45d216ac05d25cac05d216abc5d214abc5d44c5985c else 0x7deae86475c76c6475c768646487606464875c647dc7586464875864646ae46464475064644748647da5bc637d8ae0637d6adc637d4ad8637d2ad4637d03b8637ce8d8637cc8d8637ca914637cc4b4637ca280637c89a4627c69a0627c499c627c299c627c099c627bead0617bcad0617baad0617b8acc617b6acc617b4acc61)) else (if i < 67 then 0x8060f46980406469802064698000d0697fe8f8687fcb04687fab00687f8978687f6afc687f4af8687f4af4687f2af0687f0aec687ec2bc677ee2b8677ec5b8677ea288677e8284677e6284677e4278670aa9606606c954660689506609694c660969446606c95465068950650a49446509694465096940657e2538647e053864 else (if i < 68 then 0x8367586d5207586d2167546d2147546d122acc6d834b346c832b346c594b346c830a0c6c592a0c6c592b306c82eb2c6b82c5506b82ab286b828b246b826b246b824b206b822b1c6b8205146b81eb186b81cb186b81a4a06a818b146a816b146a8147846a80eb106a812b106a810b0c6a80eb086a80cb086a80a7506a8080f869 else 0x84e0f47084c0647084a064708480ec708460ec7084402c701227846f21a7586f2147586f2167546f2147546f23a1406f1221406f1261306f1221306f83cb4c6e83ab4c6e54e3cc6e842b486e8402386e544b446e542b446e540b406e83e2186e53e2186e83cb3c6e83ab3c6e1227846d122b386d8385386d50e7686d8387586d))) else (if i < 72 then (if i < 70 then 0x96b74770026bc7702682077866820774903ec7648e3ec768644a07586275c758607107485e7107485c7107485c7447485a70c74252b7073260b6c73252b6873252b6473222b6473260b6073224b6073858b5c732449c47212ab58720e4b54720e4b507212ab507285616871594168718541687159215c718520f8708500f470 else (if i < 71 then 0x87c1407c8781407c87a1407c87813c7c876bac7b874ba87b872ba47b870ba07b870b9c7b21cb987b86eb947b76ab907b21cb8c7b764b887b86eb887b13cb847a0e0b807a13cb7c7a0e0b787a46c1b87946a32c7946a3187986c15079468150794681447986a75c7886a7587886875078868748780966fc77096a687703e6e477 else 0x27abe8828964f481896be4818942cc818928c8818902b88188e2a48188c284810e4be0800e017c800e4144800e413480882bdc7f88abd87f888bd47f882bd07f884bcc7f886bcc7f884bc87f882bc47f882bc07f880bbc7e87ebb87e87ebb47e0561cc7d0b01cc7d0b21b07d04a1887d03e1807d046bb07d00e1687d0301687d)) else (if i < 74 then (if i < 73 then 0x8b625c878b45b8878b2250878b0bf0878ae934878ac2148732a1a8863221a08631046486310460863002f88665a618858aa618858a8614858a699c848a499c848a299c8444c10c834480fc838a00f88389e0f48389c0f48389a0f4838980f48330e0ec8344a0d08313cb84820e0b80820e0b7c8213cb7c820e0b788227abec82 else 0x8d4c048d8d29c88d0e88388c8ce4248c8d02988c8cec008c8cc8d88c8ca3908b63a86c8b6107cc8b6909e88b690bfc8b60c42c8b6023f48b8c6bf88a8c88c88a8c68c88a8c42508a8c22148a838538898365388950e76889838758898367588952075889214754898c0bf4888be3cc888bc24c888b8bf0888bab44888b8b4488) else (if i < 75 then 0x8ee4cc948ec4cc948ea4c8948e84b4948e64b4948e44ac943544cc933564c8933444b4933404ac932224cc922244c89212c4b4921264ac9246a32c9146a31891468150918e2878917f2c2c907f0c28908e04248f8de4248f8dc4208f66ac248e6e4c208e514c1c8e6dcc188e8dac148d8d4c108d8d89d88d5d2c0c8d8d6c088d else 0x8d6c089b8d66489b8d29c89b8d29c49b12cc489a100c449a126c409a10075c9a784c54998fac54998f8c50990962d898068c4c98046a54980b8a5498046a509809694c9709694497242b149612cc4896100c4496126c409614ac3c9610075c968f69509549ac38954cec34954cec30958f4948958f0948958f2940958f094095))))) else (if i < 89 then (if i < 82 then (if i < 79 then (if i < 77 then 0x7bc3eca17ba3eca17b83e4a191c3e4a1338c8ca03149dca033ac88a091ac84a0326c80a0336c7ca0918c78a0308c74a0312c70a091685c9f914c6c9f912c689f90e7589e9107589e90e7549e90cae49e90a6249d9086209d9066209d90461c9d9021c09c46c1b89c4681509c4681449c900c649b8fec609b8fcc5c9b8fcc589b else (if i < 78 then 0x93a0f4a750a0eca750802ca7938014a79361cca63661b0a6360188a6282180a622c168a612c140a6934cb8a5932cb4a5930cb0a592ecb0a592ccaca592a4d4a492a9e4a4926ca8a49263f4a4928ca4a4926ca4a40e0ca0a30e0c9ca30e4c98a3924c94a3836bb4a3922c90a2920c54a2922c54a2920c50a291e40ca17ba404a1 else 0x3d0598ae9566a4ae3ca244ae3c6240ae954240ae952580ae39a564ae9502a0ad3d6288ad122354ac122350ac122cccac38854cab388548ab36e4fcab36e4f8ab94e774ab94ccc8ab94acc4aa948cc0aa946190a994475ca994275ca9940750a993e750a993ccbca97fe8f8a87fcb04a87fab00a87f4af8a87f4af4a80ea074a7)) else (if i < 80 then 0x97acfcb665a618b6978cf8b5976cf4b5974cf0b5974cecb596e980b4972980b4970980b496ece8b496cce8b43c2ce4b396ace4b3968ce0b3966ce0b3964ce0b39627d8b3962cdcb36e8144b2576144b26e8134b22408fcb127e478b127c190b147a74cb195e910b09603e8b095e3e4b095ccd8af95ccd4af95acd0af958cd0af else (if i < 81 then 0x25ed1cbe262d18be99aaa4be998a94be550240bd54cb3cbd996b3cbd87cd14bc922d14bc87cbecbc922becbc3d669cbb3f0d10ba3ecd0cba404d08ba400d04ba854d04ba99425cb99925b8b9990250b998e23cb898c23cb898a580b8988d00b8986d00b8984538b7982b24b7980b24b797eb24b7372b1cb797c654b6660644b6 else 0x5002b8c54f468cc54f4284c59b8d60c49b6d5cc49a6a80c39b4a80c39b2a80c39b0ca4c3762ca4c39aed58c29acd54c29ac260c29aa6a0c29a86a0c29a8254c247ed50c29a6d4cc166ad48c1668d44c1668d40c1666d3cc19a4d38c19a2420c09a241cc05d6d34bf9a0d30bf490d2cbf41c8c4bf512d28bf99ed24bf99cd20bf))) else (if i < 85 then (if i < 83 then 0x4fe7fccc9d27fccc9ae7f8cc9d07f8cc9ce1bccb9ccc08cb9cc648cb9ca9c8cb9ca9c4cb9c8d78cb388760ca38875cca388758ca36e750ca36e748ca9c6250c99c4214c90e487cc80e460cc80e017cc812a150c89c2d74c79c03acc79bed70c79bc3acc623aac8c69bad6cc6670d68c6670abcc6504d64c5500938c55042bcc5 else (if i < 84 then 0x222d98d312cd94d3128d90d39f6064d29fa064d29f80ecd29f60ecd23ae264d239a0ccd29f45e0d19f2d8cd19f0d88d19ee3c4d19ec58cd19ea6ccd19e89e0d05d6cd8d028a9dcd09e69bcd09e49b8d06ec1d8cf576144cf9e2d10ce9e0d84ce9ded0cce9dcd80ce9dad7cce9d8144cd8e2144cd5f2144cd9d6144cd9d4134cd else 0x6a89d0db6a49ccdb6a485cdb360dccda360dc8da35edc4da22cce4daa14dc0d9a12dc0d9a10dbcd9a0edb8d9a0edb4d9a0cdb0d8a0c710d8a0a70cd8a0adacd8a08684d7a06680d7a04838d7a02838d713a4d0d61364d0d60da4c4d6a003f4d6470da8d59febf4d59fc3ccd560c42cd560c41cd56dcda4d45ccda0d45cad9cd4)) else (if i < 87 then (if i < 86 then 0xa36e14e4a347dce4a327dce4a307dce4670e10e366c824e36706b4e3a2e3dce2568250e2a2c3b0e2a2ae0ce1a28e08e1a26e04e1a24e00e1a22dfce1672544e0674df8e0678df4e0676df0e0a20b18e09a6decdfa1ede8df76ade4dfa1cde0df44a57cdea1a578de442690dea18ddcdda18624dd23edd8dc246dd4dca16dd0db else 0xa0c944eea0a940eea0a9f0eea58dcced3cadc4ed6e8e3ced6e8e38eda5602ceca56014eca543cceba52e34eba502a4eba4e200eba4c37ceba4a2bceaa482b8ea5d02b8eaa46284ea8d0e30e98cce30e9a44e2ce925ad60e8a42e28e86e4e24e823ee20e8246e1ce8a400f4e7a3e0f4e7a3c0ece7a3a41ce6a3828ce627ae18e5) else (if i < 88 then 0xa68e6cfaa66e68fa63e25cf963c5b8f9632424f95645a8f855e690f8974e64f7974e60f7614e5cf6610dc8f6a64ce4f60e0b80f50e0b7cf513cb7cf5a62e58f4a60e58f4a5e838f3a5c420f3658e54f2658e50f2a5a710f185a70cf112ce4cf0126e48f00e4e44f00e4e40f0222e3cef0e0e3cef224e38ef0e0e38efa0c9f4ee else 0xa92a8904a90e8103a8ee7d03a8ce7903a2e6a502a2c69d0256828902a8a3cd01a8825101a862b1016581b90097c1a9006601a10065814500a84e74ff9ce9d0ffa829d0ffa80c08ffa7e1a8fea7c1a0fe854150fe854144fea7a80cfda787fcfda767f8fda741c0fca721c0fca701bcfca6e1bcfca6ce70fba6a33cfaa68324fa)))) else (if i < 95 then (if i < 92 then (if i < 90 then 0xaa01411187a14111648b8510a9eb7d10644bed109265490f9265450fa9ce990e27ae950d222e910ca9ae8d0c0e05650c0e42050ca98bf50b9fc3cd0b9fc5750ba42d790a0e0a0d09126135090e4135095ec29d08122c9107222e8907122c51071fca4d066461bd0620ed190520ea9d0522aa9905a96e8504a94e8504a92a8d04 else (if i < 91 then 0x4005811c4f0c8d1b4f2c7d1bab0ead1baae2711aaac0f51aaaa0f51aaa80f51a5141351920e1351922a1311927e199185cc1911847a141186de1411827e95d1727c9591747a94d17aa6ea916aa4ea516920b491687a2351606c9551506a951150a89491506c949153d628914410ea113406e9d1340432d1385415113aa283912 else 0xac2ebd2a6f0911296ee3e9295de3e92949c7312849872928ac0b1127a3a75d2697edc125a28dbd25372e1d2520eeb924a0c9f523a0c94523a0a9f123abe42522abc3e922abaa9d21ab8a9d21ab6a992113cb7d20266ac91f6704291f278d691f148abd1fab4eb51eab2eb11e0964151d4204151d4125991c4062451c4042411c)) else (if i < 93 then 0xae2eed37440ee937ae03493665891d36ae091d36adeee535adc205353dc21534ada56534ad82a13346a2a133468289338e21453245032d314503193166aee130668edd30666ed930ad6ed52fad4ed12fad2ecd2ead0ec92eaceec52e7c87792d7c67752d7c47592dacc9992caca7f52bac8ec12bac62192bac4ddd2aac4ebd2a else (if i < 94 then 0x21429147266f0546670f014666c42946af80f545af60f545af409944af24ed43af04e5436684dd430d8efd42478235420d820d42aeeef941aeeef5411c60f54015c2694015a269406da3ed3faec2e93eaeaa353e0dc2c53d0969413c6102b93b60a3b13bae82853b610a4d3a614ef13aae6ef13aae427d392a82a13828e28938 else 0x870f255ca28dbd5b372f215b0e0f1d5a0e0f195aa9eb7d59b08c5558922c555723cf1556b0642155b04421542b8aa1532b6a9553ab8a9d52128f115143edb150442dad50128f114fb02db14eb00dad4e58edb14d57edad4d5f0f0d4c7e0f094b646b8d4b6dc9f54a5149f14aafe94549afc94149afa269481222cd4721429d47))) else (if i < 98 then (if i < 96 then 0xb30f596db2e3056c70e3056c0e017d6b12a8796b8d69d96ab2cc096ab2ac8569b2a925696d4f5568b28f5168b2642967b2442967b2227566b2075d65b1e75165b1c51d64b1af4d63b18f4963b1630562b16f4562b14f4161b12f3d61b10f3960b0ef35603dc7a95f3f07a15f2e4f315e2e4f2d5eb0cc1d5db0ac195d874f295c else (if i < 97 then 0xb5824d81b5622980b5421580b528057f4106517eb506417e5766197db4e6497cb4c6497c238f917bb4a17d7ab48f8d79b46f8979b44f85785d21917759850d77b42b19767c89a5757c69a175b40f8174b3ef8174b3cf7d73b3af7973b38f7572b36f7172b34f6d71a0cf69710e062570b32f656f406f616f92af5d6e36cf5d6e else 0xb7afb594b78fb194282fad93b76fa9923ae3799139a2759150efa990b742458f4ae2418f91269d8e9125818eb72e758db724758db703fd8c2381498b20efa58ab6efa1890faf9d895d4f9988764f9988b6cf4d87b6af4987576145866e813586b68f9585b6625184b6421584b6289583b6088d83b5e85d82b5c85182b5ae3181)) else (if i < 100 then (if i < 99 then 0xba03e1acb9e401ab2eafd5aa2b6a95a9ab8a9da8b9ca9da7b9a70da6b98c99a5126fd1a4b96cc1a3b943e1a27defcda17deae9a087a74d9fb922699eb902699eb8e5819db8c5819d484fc99c5ca8f99c1204399b116fc59bb8a3919ab8886d9ab86b1199b84fc198b82fbd98b80fb997b7efb997b7c211965147fd955127f995 else 0x910759ccbc1021cbbbf01dca46c1b9c90e5019c8bbd015c7bba329c68d1011c5468631c4bb8979c3bb700dc299d009c1bb5005c0407001bfbb2801be10cffdbd8d29c5bc9daff9bbbb0ff5babae429b920eff1b8bacfedb7baa809b6ba8981b513cfe9b4ba6e3db3468cddb210afe5b1ba4fe1b08f0fddaf984fd9aeba23e1ad) else (if i < 101 then 0xada0cdecbe01d9ebbde145ea6e8135e9bdc2cde8123045e7bdb041e6a9b03de5bd9039e46b82f9e3bd6979e2aa7035e15ec48de0b9c3e9df0e4c99de122131dd25e429dcbd5031dbbd24b5dabd102dd9bce89dd8bcca89d766acf5d6bca251d5b68d01d45ac925d3bc82ddd2bc7029d15aaab1d00e5025cfbc4145cebc2f89cd else 0xbeb05606bf9066050d867a04bf65e60392d06202260ac601bf40160076505dff448245febf22b9fdbf0459fc839059fbbef04dfa0e0cc5f912294df8beccb9f7beb055f600f051f56f904df4be8581f3be6175f2be44d1f16023f5f0be2a69ef87a785ee27b049ed)))))))
def receiptsAt (i : Nat) := Routing.nthPacked 32 32 receipts i
def selected : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, mask, code =>
    if mask % 2 == 0 then selected n (mask >>> 1) (code >>> 10)
    else code % 1024 :: selected n (mask >>> 1) (code >>> 10)
def addExtra (x : Nat) (xs : List Nat) : List Nat := if x == 0 then xs else ins (x-1) xs
def rowBank (i : Nat) : List Nat :=
  let c := bankCodeAt i
  let anchor := anchorAt (c % 256)
  let base := selected (anchor % 16) ((c >>> 8) % 1024) (anchor >>> 4)
  let ws := addExtra ((c >>> 18) % 1024) (addExtra ((c >>> 28) % 1024) base)
  ws.map (fun x => Routing.expandMask (wordsAt x))
def row (i : Nat) : Row :=
  let h := headersAt i
  let x := cutsAt (h >>> 13)
  ⟨h % 16, (h >>> 4) % 2, rowBank i, Routing.expandMask (x % 68719476736), (x >>> 36) % 1024, x >>> 46, (h >>> 9) % 16⟩
def wHash (w : Nat) := let y := w % 2305843009213693951; (y*y+17*y+31) % 2305843009213693951
def sig (k u : Nat) (ws : List Nat) :=
  (k*34578193+u*9341161+ws.length*388733897+ws.foldl (fun v w => v + wHash w) 0) % 2305843009213693951
def lookup (k u : Nat) (ws : List Nat) :=
  let a := sig k u ws
  let v := slotsAt ((a/5710+shiftsAt (a % 5710)) % 19191)
  if v == 0 then 5161 else v-1
def pCells : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => ([0, 3, 4, 6, 9, 11, 13, 18, 19, 20, 21, 22, 24, 27, 28, 34] : List Nat).getD (v % 16) 36 :: pCells n (v >>> 4)
def nCells : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => ([1, 2, 5, 7, 8, 10, 12, 14, 15, 16, 17, 23, 25, 26, 29, 30, 31, 32, 33, 35] : List Nat).getD (v % 32) 36 :: nCells n (v >>> 5)
def rcpt (i : Nat) : Nat × List Nat × List Nat :=
  let v := receiptsAt i
  let p := positivesAt ((v >>> 10) % 2048)
  let n := negativesAt (v >>> 21)
  (v % 1024,pCells (p % 16) (p >>> 4),nCells (n % 16) (n >>> 4))
def makeData (check : Nat → Nat → Nat → List Nat → Bool) : Data :=
  ⟨1903,row,lookup,check⟩
end PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast

namespace PEqualNP.Outside.V_meta_124947__k13.Small

def repeatBits (w width : Nat) : Nat :=
  if width == 0 then 0 else (w * (((1 <<< (width * ((P+width-1)/width))) - 1) / ((1 <<< width) - 1))) &&& M60
def bank (m pos neg : Nat) : List Nat :=
  let values := List.range (1 <<< m)
  let ps := values.filter (fun x => pos.testBit x)
  let ns := values.filter (fun x => neg.testBit x)
  let h := ps.length*ns.length
  (List.range m).map (fun i =>
    let atPos := (List.range h).foldl (fun w t => if (ps.getD (t/ns.length) 0).testBit i then w ||| (1 <<< t) else w) 0
    let atNeg := (List.range h).foldl (fun w t => if (ns.getD (t % ns.length) 0).testBit i then w ||| (1 <<< t) else w) 0
    repeatBits atPos h ||| ((repeatBits atNeg h) <<< P))
def reject (j : Nat) (l : List Nat) : Bool :=
  l.sublists.all (fun c => !viable j c || !canReadOnce j c || !smart j c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rejects {j : Nat} {l : List Nat} (hn : l.Nodup)
    (h : reject j l = true) : ¬build bopP uopP M60 j l.toFinset := by
  apply Routing.checkSubset hn h
  intro c nd hit bad
  simp [live_viable nd bad,canReadOnce_sound nd bad,smart_complete j c nd bad] at hit

def single (m p n k : Nat) : Bool :=
  Routing.coldForce (bank m p n) (fun l => reject k l.dedup)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem single_sound {m p n k : Nat} (h : single m p n k = true) :
    ¬build bopP uopP M60 k (bank m p n).toFinset := by
  simp only [single,Routing.coldForce_eq] at h
  have hr := rejects (List.nodup_dedup _) h
  simpa using hr

structure Entry where
  vars : Nat
  gates : Nat
  positive : Nat
  negative : Nat
  deriving DecidableEq, Inhabited
def verifyEntry (e : Entry) := single e.vars e.positive e.negative e.gates
def refutes (e : Entry) := ¬build bopP uopP M60 e.gates (bank e.vars e.positive e.negative).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem entry_refutes {e : Entry} (h : verifyEntry e = true) : refutes e := single_sound h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bySmallPool {f : Nat → Nat} (hf : Restriction f) {k : Nat} {s : Finset Nat} {e : Entry}
    (v : refutes e) (loss : k - lost f s ≤ e.gates)
    (sub : pool f s ⊆ (bank e.vars e.positive e.negative).toFinset) :
    ¬live bopP uopP M60 k s := by
  intro h
  obtain ⟨j, bound, hb⟩ := restrict_live hf h
  exact v (build_mono (build_sub sub hb) (by omega))

def shuffleCode (ps ns : List Nat) : List (Nat × Nat) :=
  let a := ps.length
  let b := ns.length
  (List.range a).map (fun i => (ps.getD i 0, repeatBits (((1 <<< b)-1) <<< (i*b)) (a*b))) ++
  (List.range b).map (fun i => (ns.getD i P, repeatBits (1 <<< i) b <<< P))

def mapFits (k : Nat) (ws : List Nat) (e : Entry) (ps ns : List Nat) : Bool :=
  let sh := shuffleCode ps ns
  let f := wShuffle sh
  let s := bank e.vars e.positive e.negative
  wSafe sh &&
  decide (k ≤ e.gates + (ws.filter (fun w => decide (Dead (f w)))).length) &&
  ws.all (fun w => let z := f w; decide (Dead z) || s.contains z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lost_eq_length {ws : List Nat} (nd : ws.Nodup) (f : Nat → Nat) :
   lost f ws.toFinset = (ws.filter (fun x => decide (Dead (f x)))).length := by
  calc
    _ = (ws.filter (fun x => decide (Dead (f x)))).toFinset.card := by
      apply congrArg Finset.card
      ext x
      simp
    _ = _ := List.toFinset_card_of_nodup (nd.filter _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mapFits_sound {k : Nat} {ws ps ns : List Nat} {e : Entry} (nd : ws.Nodup) (v : refutes e)
    (hc : mapFits k ws e ps ns = true) : ¬live bopP uopP M60 k ws.toFinset := by
  let sh := shuffleCode ps ns
  let f := wShuffle sh
  let b := bank e.vars e.positive e.negative
  change (wSafe sh && decide (k ≤ e.gates + (ws.filter _).length) && ws.all _) = true at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  apply bySmallPool (wShuffle_hom (wSafe_valid hc.1.1)) v
  · rw [lost_eq_length nd]
    have h : k ≤ e.gates + (ws.filter (fun x => decide (Dead (wShuffle sh x)))).length := hc.1.2
    omega
  · intro z hz
    obtain ⟨hz,ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have fit := List.all_eq_true.mp hc.2 x (List.mem_toFinset.mp hx)
    change (decide (Dead (f x)) || b.contains (f x)) = true at fit
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at fit
    exact List.mem_toFinset.mpr (fit.resolve_left ha)
def posIndex : List Nat := [0, 640, 640, 20, 40, 640, 60, 640, 640, 80, 640, 100, 640, 120, 640, 640, 640, 640, 140, 160, 180, 200, 220, 640, 240, 640, 640, 260, 280, 640, 640, 640, 640, 640, 300, 640]
def negIndex : List Nat := [640, 320, 321, 640, 640, 322, 640, 323, 324, 640, 325, 640, 326, 640, 327, 328, 329, 330, 640, 640, 640, 640, 640, 331, 640, 332, 333, 640, 640, 334, 335, 336, 337, 338, 640, 339]
def cellFits (k : Nat) (ws : List Nat) (e : Entry) (ps ns : List Nat) :=
  mapFits k ws e (ps.map (fun i => posIndex.getD i 640)) (ns.map (fun i => negIndex.getD i 640))

namespace Plan
def f0 : List Entry := [⟨2,3,9,6⟩,⟨2,3,6,9⟩,⟨3,4,27,36⟩,⟨3,4,24,97⟩,⟨4,5,280,577⟩,⟨4,5,24,2086⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok0 : f0.all verifyEntry = true := by decide +kernel
def f1 : List Entry := [⟨4,5,386,1057⟩,⟨4,6,300,577⟩,⟨4,4,26,577⟩,⟨5,6,66112,393505⟩,⟨4,6,577,300⟩,⟨4,6,300,5138⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok1 : f1.all verifyEntry = true := by decide +kernel
def f2 : List Entry := [⟨4,5,644,8202⟩,⟨5,6,131904,17043458⟩,⟨5,6,66112,133141⟩,⟨4,6,280,4673⟩,⟨4,5,280,4674⟩,⟨4,4,24,2081⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok2 : f2.all verifyEntry = true := by decide +kernel
def f3 : List Entry := [⟨5,5,67728,532481⟩,⟨5,6,66432,147457⟩,⟨4,4,386,16393⟩,⟨3,3,9,36⟩,⟨4,6,296,643⟩,⟨5,5,98306,4194817⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok3 : f3.all verifyEntry = true := by decide +kernel
def f4 : List Entry := [⟨5,6,66180,18875393⟩,⟨4,5,584,1154⟩,⟨5,6,147523,65920⟩,⟨5,6,532505,66176⟩,⟨5,6,131904,16777345⟩,⟨4,6,300,1554⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok4 : f4.all verifyEntry = true := by decide +kernel
def f5 : List Entry := [⟨4,5,644,8456⟩,⟨5,6,66112,393516⟩,⟨4,5,856,1058⟩,⟨3,4,26,100⟩,⟨3,3,24,130⟩,⟨4,5,296,2066⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok5 : f5.all verifyEntry = true := by decide +kernel
def f6 : List Entry := [⟨4,4,24,8257⟩,⟨5,6,67729,1048840⟩,⟨4,5,32774,641⟩,⟨5,6,66112,4194691⟩,⟨5,6,66120,1052934⟩,⟨5,6,66176,34086921⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok6 : f6.all verifyEntry = true := by decide +kernel
def f7 : List Entry := [⟨5,6,300,262675⟩,⟨5,6,67728,528385⟩,⟨3,5,134,41⟩,⟨5,5,98312,2099201⟩,⟨5,6,66432,132129⟩,⟨4,5,584,10260⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok7 : f7.all verifyEntry = true := by decide +kernel
def f8 : List Entry := [⟨4,5,386,1568⟩,⟨5,6,147480,1050626⟩,⟨5,6,66176,33824769⟩,⟨4,6,583,280⟩,⟨5,6,147457,4194690⟩,⟨4,5,24,2146⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok8 : f8.all verifyEntry = true := by decide +kernel
def f9 : List Entry := [⟨5,6,66120,136240⟩,⟨5,5,163844,536870922⟩,⟨4,6,386,1569⟩,⟨5,6,296,524818⟩,⟨4,5,961,16386⟩,⟨4,5,600,4134⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok9 : f9.all verifyEntry = true := by decide +kernel
def f10 : List Entry := [⟨5,6,132480,532513⟩,⟨5,6,67745,2097416⟩,⟨4,4,32774,8321⟩,⟨5,6,131908,331784⟩,⟨5,6,641,16777262⟩,⟨4,6,386,2593⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok10 : f10.all verifyEntry = true := by decide +kernel
def f11 : List Entry := [⟨4,6,360,534⟩,⟨5,6,131648,34086913⟩,⟨4,5,644,1064⟩,⟨5,6,66176,163843⟩,⟨4,6,901,1042⟩,⟨5,6,300,4194835⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok11 : f11.all verifyEntry = true := by decide +kernel
def f12 : List Entry := [⟨5,6,147457,266250⟩,⟨4,5,32792,2081⟩,⟨4,5,644,8201⟩,⟨5,6,532481,132484⟩,⟨5,6,66112,4341764⟩,⟨5,6,66176,17039402⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok12 : f12.all verifyEntry = true := by decide +kernel
def f13 : List Entry := [⟨4,5,641,1066⟩,⟨5,6,67744,532489⟩,⟨5,6,66176,16779556⟩,⟨5,6,582,394544⟩,⟨5,6,360,132116⟩,⟨4,5,644,16393⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok13 : f13.all verifyEntry = true := by decide +kernel
def f14 : List Entry := [⟨5,5,163844,2098177⟩,⟨4,5,32774,577⟩,⟨4,4,644,322⟩,⟨5,6,706,4342024⟩,⟨4,4,393,2064⟩,⟨5,6,532489,67728⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok14 : f14.all verifyEntry = true := by decide +kernel
def f15 : List Entry := [⟨5,6,67200,2097414⟩,⟨5,6,582,656688⟩,⟨4,5,280,4194⟩,⟨4,4,134,577⟩,⟨5,5,386,67108897⟩,⟨4,6,24,2151⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok15 : f15.all verifyEntry = true := by decide +kernel
def f16 : List Entry := [⟨4,4,649,2064⟩,⟨5,6,147521,4195458⟩,⟨5,6,131908,69642⟩,⟨5,5,147460,262592⟩,⟨4,6,2194,4617⟩,⟨4,5,2465,8200⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok16 : f16.all verifyEntry = true := by decide +kernel
def f17 : List Entry := [⟨4,5,2449,4104⟩,⟨5,6,147460,2098202⟩,⟨4,6,600,4482⟩,⟨4,5,24,41030⟩,⟨5,6,147524,66689⟩,⟨5,6,131904,17109000⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok17 : f17.all verifyEntry = true := by decide +kernel
def f18 : List Entry := [⟨5,6,98314,262785⟩,⟨5,5,8421634,67108993⟩,⟨5,5,66176,526610⟩,⟨4,5,2194,16393⟩,⟨3,5,24,230⟩,⟨5,6,147462,270401⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok18 : f18.all verifyEntry = true := by decide +kernel
def f19 : List Entry := [⟨5,6,67200,147460⟩,⟨4,5,33344,2177⟩,⟨5,6,532501,133696⟩,⟨5,6,147476,1313793⟩,⟨4,5,577,280⟩,⟨3,4,134,24⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok19 : f19.all verifyEntry = true := by decide +kernel
def f20 : List Entry := [⟨5,6,131904,20971652⟩,⟨5,6,66240,16924676⟩,⟨5,5,622608,536871041⟩,⟨4,6,6274,296⟩,⟨4,5,582,1200⟩,⟨4,4,646,1056⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok20 : f20.all verifyEntry = true := by decide +kernel
def f21 : List Entry := [⟨5,6,163860,270339⟩,⟨5,6,147480,269750274⟩,⟨5,6,66240,147457⟩,⟨5,6,296,528390⟩,⟨4,6,900,16393⟩,⟨3,4,24,226⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok21 : f21.all verifyEntry = true := by decide +kernel
def f22 : List Entry := [⟨5,6,131908,17829896⟩,⟨5,6,66432,132161⟩,⟨5,6,66240,20971778⟩,⟨5,6,66176,17301562⟩,⟨5,6,66176,1573154⟩,⟨5,5,8421634,134217857⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok22 : f22.all verifyEntry = true := by decide +kernel
def f23 : List Entry := [⟨4,6,584,10262⟩,⟨4,6,386,16905⟩,⟨4,5,2177,8264⟩,⟨5,6,137344,1573384⟩,⟨5,6,132481,33554452⟩,⟨5,6,132224,8684292⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok23 : f23.all verifyEntry = true := by decide +kernel
def f24 : List Entry := [⟨5,6,131908,328736⟩,⟨5,6,66240,17317889⟩,⟨5,5,557072,134217761⟩,⟨5,5,163904,134217858⟩,⟨5,5,644,536870954⟩,⟨4,6,1698,8456⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok24 : f24.all verifyEntry = true := by decide +kernel
def f25 : List Entry := [⟨4,6,660,2081⟩,⟨3,5,61,66⟩,⟨3,4,41,66⟩,⟨5,6,229380,25165834⟩,⟨5,6,163860,134217761⟩,⟨5,6,137344,2621704⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok25 : f25.all verifyEntry = true := by decide +kernel
def f26 : List Entry := [⟨5,6,133264,34082817⟩,⟨5,6,132480,530436⟩,⟨5,6,131904,67174531⟩,⟨5,6,66120,17833988⟩,⟨5,6,66120,1183748⟩,⟨5,6,577,524592⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok26 : f26.all verifyEntry = true := by decide +kernel
def f27 : List Entry := [⟨4,6,900,6154⟩,⟨4,6,660,1057⟩,⟨4,5,2192,4680⟩,⟨4,4,1664,8452⟩,⟨4,4,582,1072⟩,⟨3,4,24,134⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok27 : f27.all verifyEntry = true := by decide +kernel
def f28 : List Entry := [⟨5,6,147480,1146882⟩,⟨5,6,147476,68640⟩,⟨5,6,132480,18874408⟩,⟨5,6,131904,17055746⟩,⟨5,6,98310,1050625⟩,⟨5,6,66176,17072130⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok28 : f28.all verifyEntry = true := by decide +kernel
def f29 : List Entry := [⟨5,6,66176,133157⟩,⟨5,6,66120,135174⟩,⟨5,5,147457,66688⟩,⟨4,6,394,2081⟩,⟨4,6,300,16915⟩,⟨5,6,198016,262698⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok29 : f29.all verifyEntry = true := by decide +kernel
def f30 : List Entry := [⟨5,6,147840,20972554⟩,⟨5,6,147465,268501028⟩,⟨5,6,132480,528417⟩,⟨5,6,131904,67178498⟩,⟨5,6,131648,75778⟩,⟨5,6,66176,657696⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok30 : f30.all verifyEntry = true := by decide +kernel
def f31 : List Entry := [⟨5,6,66120,4341762⟩,⟨5,6,66112,4341761⟩,⟨5,6,900,268437514⟩,⟨5,5,66176,526658⟩,⟨4,6,643,296⟩,⟨4,6,585,4102⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok31 : f31.all verifyEntry = true := by decide +kernel
def f32 : List Entry := [⟨4,6,584,2466⟩,⟨4,6,105,532⟩,⟨4,5,296,644⟩,⟨4,4,2192,296⟩,⟨4,4,616,1042⟩,⟨4,4,392,6160⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok32 : f32.all verifyEntry = true := by decide +kernel
def f33 : List Entry := [⟨4,4,134,8257⟩,⟨3,3,104,22⟩,⟨5,6,132240,528385⟩,⟨5,6,132224,41943618⟩,⟨5,6,131904,20972546⟩,⟨5,6,71808,1048856⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok33 : f33.all verifyEntry = true := by decide +kernel
def f34 : List Entry := [⟨5,6,67745,2105352⟩,⟨5,6,67728,17301537⟩,⟨5,6,66120,1053954⟩,⟨5,6,300,67109395⟩,⟨5,5,136256,262432⟩,⟨5,5,66112,1442816⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok34 : f34.all verifyEntry = true := by decide +kernel
def f35 : List Entry := [⟨5,5,384,8390697⟩,⟨4,6,1680,2084⟩,⟨4,6,390,577⟩,⟨4,6,296,6273⟩,⟨4,5,2192,8264⟩,⟨4,5,644,2344⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok35 : f35.all verifyEntry = true := by decide +kernel
def f36 : List Entry := [⟨5,6,536581,268451842⟩,⟨5,6,532768,66176⟩,⟨5,6,198016,262672⟩,⟨5,6,136256,524580⟩,⟨5,6,132740,270338⟩,⟨5,6,132480,595968⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok36 : f36.all verifyEntry = true := by decide +kernel
def f37 : List Entry := [⟨5,6,132224,540682⟩,⟨5,6,132210,1049092⟩,⟨5,6,131904,4260896⟩,⟨5,6,131652,335874⟩,⟨5,6,66176,17307650⟩,⟨5,5,2147483672,528385⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok37 : f37.all verifyEntry = true := by decide +kernel
def f38 : List Entry := [⟨5,5,397888,1049612⟩,⟨5,5,280,2098177⟩,⟨4,6,644,2400⟩,⟨4,5,576,10388⟩,⟨4,5,408,2081⟩,⟨4,5,296,32774⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok38 : f38.all verifyEntry = true := by decide +kernel
def f39 : List Entry := [⟨4,5,296,6658⟩,⟨4,5,296,6288⟩,⟨3,4,129,22⟩,⟨5,6,664128,2099221⟩,⟨5,6,622609,17825800⟩,⟨5,6,598400,2099201⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok39 : f39.all verifyEntry = true := by decide +kernel
def f40 : List Entry := [⟨5,6,561170,268435585⟩,⟨5,6,532501,132672⟩,⟨5,6,532500,67109025⟩,⟨5,6,532481,2165120⟩,⟨5,6,426368,33557572⟩,⟨5,6,229380,1073741833⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok40 : f40.all verifyEntry = true := by decide +kernel
def f41 : List Entry := [⟨5,6,198016,266760⟩,⟨5,6,147585,67176512⟩,⟨5,6,147464,1074036742⟩,⟨5,6,147460,2622465⟩,⟨5,6,132240,1053192⟩,⟨5,6,131652,33890320⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok41 : f41.all verifyEntry = true := by decide +kernel
def f42 : List Entry := [⟨5,6,67744,17043978⟩,⟨5,6,67729,1049100⟩,⟨5,6,67728,1576968⟩,⟨5,6,67200,131364⟩,⟨5,6,66240,147716⟩,⟨5,6,66176,393512⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok42 : f42.all verifyEntry = true := by decide +kernel
def f43 : List Entry := [⟨5,6,66112,394384⟩,⟨5,6,1665,16777254⟩,⟨5,6,706,540960⟩,⟨5,6,643,524576⟩,⟨5,6,360,33555476⟩,⟨5,5,622608,33554561⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok43 : f43.all verifyEntry = true := by decide +kernel
def f44 : List Entry := [⟨5,5,163841,4194946⟩,⟨5,5,133264,540673⟩,⟨5,5,71808,2097416⟩,⟨5,5,66176,17303568⟩,⟨5,5,66176,270337⟩,⟨5,5,408,8389121⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok44 : f44.all verifyEntry = true := by decide +kernel
def f45 : List Entry := [⟨5,5,281,2101252⟩,⟨4,6,2194,5160⟩,⟨4,6,900,4169⟩,⟨4,6,646,1121⟩,⟨4,6,641,300⟩,⟨4,6,300,1602⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok45 : f45.all verifyEntry = true := by decide +kernel
def f46 : List Entry := [⟨4,6,280,4737⟩,⟨4,5,1682,4104⟩,⟨4,5,1664,6154⟩,⟨4,5,964,16394⟩,⟨4,5,646,2081⟩,⟨4,5,387,532⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok46 : f46.all verifyEntry = true := by decide +kernel
def f47 : List Entry := [⟨4,5,384,1656⟩,⟨4,5,360,532⟩,⟨4,5,280,4738⟩,⟨4,4,32792,640⟩,⟨4,4,296,6160⟩,⟨3,4,134,97⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok47 : f47.all verifyEntry = true := by decide +kernel
def f48 : List Entry := [⟨5,6,622608,268435585⟩,⟨5,6,532489,2228608⟩,⟨5,6,532481,2099588⟩,⟨5,6,229441,20971522⟩,⟨5,6,213124,16777282⟩,⟨5,6,164416,4261890⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok48 : f48.all verifyEntry = true := by decide +kernel
def f49 : List Entry := [⟨5,6,163972,8455680⟩,⟨5,6,147524,263192⟩,⟨5,6,147484,66592⟩,⟨5,6,147457,266370⟩,⟨5,6,132480,17303616⟩,⟨5,6,132224,526884⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok49 : f49.all verifyEntry = true := by decide +kernel
def f50 : List Entry := [⟨5,6,131908,16777240⟩,⟨5,6,131904,66690⟩,⟨5,6,131656,34613252⟩,⟨5,6,131650,33556513⟩,⟨5,6,75909,262688⟩,⟨5,6,67744,270345⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok50 : f50.all verifyEntry = true := by decide +kernel
def f51 : List Entry := [⟨5,6,67728,17309697⟩,⟨5,6,66176,17334273⟩,⟨5,6,66176,17047553⟩,⟨5,6,66176,133187⟩,⟨5,6,66120,147728⟩,⟨5,6,66120,147459⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok51 : f51.all verifyEntry = true := by decide +kernel
def f52 : List Entry := [⟨5,6,66112,393604⟩,⟨5,6,644,33826080⟩,⟨5,6,360,136196⟩,⟨5,6,296,528898⟩,⟨5,5,675841,536870916⟩,⟨5,5,147584,8390720⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok52 : f52.all verifyEntry = true := by decide +kernel
def f53 : List Entry := [⟨5,5,147464,1312770⟩,⟨5,5,577,524560⟩,⟨5,5,384,8390680⟩,⟨4,6,684,8258⟩,⟨4,5,1664,10244⟩,⟨4,5,644,9224⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok53 : f53.all verifyEntry = true := by decide +kernel
def f54 : List Entry := [⟨4,5,576,3504⟩,⟨4,5,384,6246⟩,⟨4,4,32774,8257⟩,⟨4,4,644,8257⟩,⟨4,4,24,36897⟩,⟨5,6,688145,35653636⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok54 : f54.all verifyEntry = true := by decide +kernel
def f55 : List Entry := [⟨5,6,688145,2097416⟩,⟨5,6,622594,268443657⟩,⟨5,6,598400,69468161⟩,⟨5,6,536641,81922⟩,⟨5,6,536581,81960⟩,⟨5,6,532864,8389152⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok55 : f55.all verifyEntry = true := by decide +kernel
def f56 : List Entry := [⟨5,6,532801,2113576⟩,⟨5,6,532800,8389136⟩,⟨5,6,532489,2163328⟩,⟨5,6,532489,67744⟩,⟨5,6,532484,263040⟩,⟨5,6,532481,2099222⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok56 : f56.all verifyEntry = true := by decide +kernel
def f57 : List Entry := [⟨5,6,526465,147464⟩,⟨5,6,229440,25165954⟩,⟨5,6,229380,18874377⟩,⟨5,6,229380,4210697⟩,⟨5,6,198016,528385⟩,⟨5,6,164224,8455170⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok57 : f57.all verifyEntry = true := by decide +kernel
def f58 : List Entry := [⟨5,6,148614,262720⟩,⟨5,6,147841,33554520⟩,⟨5,6,147776,4195968⟩,⟨5,6,147588,34086976⟩,⟨5,6,147587,65864⟩,⟨5,6,147544,1052678⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok58 : f58.all verifyEntry = true := by decide +kernel
def f59 : List Entry := [⟨5,6,147524,67200⟩,⟨5,6,147480,268439590⟩,⟨5,6,147480,67108962⟩,⟨5,6,147476,67104⟩,⟨5,6,147460,536870985⟩,⟨5,6,147460,262856⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok59 : f59.all verifyEntry = true := by decide +kernel
def f60 : List Entry := [⟨5,6,137360,524576⟩,⟨5,6,137344,2097432⟩,⟨5,6,136320,17301544⟩,⟨5,6,133264,528386⟩,⟨5,6,133264,66344⟩,⟨5,6,133249,1056778⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok60 : f60.all verifyEntry = true := by decide +kernel
def f61 : List Entry := [⟨5,6,132740,67207170⟩,⟨5,6,132480,17305608⟩,⟨5,6,132480,528386⟩,⟨5,6,132242,1064968⟩,⟨5,6,132225,69644⟩,⟨5,6,132208,1057032⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok61 : f61.all verifyEntry = true := by decide +kernel
def f62 : List Entry := [⟨5,6,131912,68223012⟩,⟨5,6,131908,81930⟩,⟨5,6,131904,83955720⟩,⟨5,6,131904,16778370⟩,⟨5,6,131656,16793730⟩,⟨5,6,131654,33555760⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok62 : f62.all verifyEntry = true := by decide +kernel
def f63 : List Entry := [⟨5,6,67728,147465⟩,⟨5,6,67201,33554468⟩,⟨5,6,67200,2232326⟩,⟨5,6,66432,67240003⟩,⟨5,6,66432,16909344⟩,⟨5,6,66244,4194568⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok63 : f63.all verifyEntry = true := by decide +kernel
def f64 : List Entry := [⟨5,6,66176,401410⟩,⟨5,6,66176,270410⟩,⟨5,6,66120,1315104⟩,⟨5,6,66112,4327430⟩,⟨5,6,66112,917808⟩,⟨5,6,66112,394369⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok64 : f64.all verifyEntry = true := by decide +kernel
def f65 : List Entry := [⟨5,6,300,1073742355⟩,⟨5,5,532864,33556504⟩,⟨5,5,530560,1056776⟩,⟨5,5,148352,16779328⟩,⟨5,5,147588,268435522⟩,⟨5,5,133264,540674⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok65 : f65.all verifyEntry = true := by decide +kernel
def f66 : List Entry := [⟨5,5,98312,524928⟩,⟨5,5,75904,524576⟩,⟨5,5,66176,34080784⟩,⟨5,5,65920,16783376⟩,⟨5,5,6274,1048840⟩,⟨5,5,392,532577⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok66 : f66.all verifyEntry = true := by decide +kernel
def f67 : List Entry := [⟨4,6,1665,296⟩,⟨4,6,664,2081⟩,⟨4,6,662,1120⟩,⟨4,6,301,1042⟩,⟨4,6,280,711⟩,⟨4,5,1680,296⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok67 : f67.all verifyEntry = true := by decide +kernel
def f68 : List Entry := [⟨4,5,1664,8520⟩,⟨4,5,708,1048⟩,⟨4,5,644,10528⟩,⟨4,5,644,2113⟩,⟨4,5,600,4226⟩,⟨4,5,280,4644⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok68 : f68.all verifyEntry = true := by decide +kernel
def f69 : List Entry := [⟨4,5,24,36902⟩,⟨5,6,8421640,16781441⟩,⟨5,6,8421634,16908417⟩,⟨5,6,622594,1056777⟩,⟨5,6,557057,67728⟩,⟨5,6,532864,17041448⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok69 : f69.all verifyEntry = true := by decide +kernel
def f70 : List Entry := [⟨5,6,532816,33554561⟩,⟨5,6,532752,1051137⟩,⟨5,6,532501,67240512⟩,⟨5,6,532489,268501632⟩,⟨5,6,532489,4260480⟩,⟨5,6,532489,133280⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok70 : f70.all verifyEntry = true := by decide +kernel
def f71 : List Entry := [⟨5,6,532485,67728⟩,⟨5,6,532484,537006152⟩,⟨5,6,532481,67748⟩,⟨5,6,532481,67200⟩,⟨5,6,530576,1048872⟩,⟨5,6,434208,536936576⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok71 : f71.all verifyEntry = true := by decide +kernel
def f72 : List Entry := [⟨5,6,401728,33556500⟩,⟨5,6,401480,33554468⟩,⟨5,6,198016,2367490⟩,⟨5,6,198016,266816⟩,⟨5,6,163860,4196353⟩,⟨5,6,147840,16778314⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok72 : f72.all verifyEntry = true := by decide +kernel
def f73 : List Entry := [⟨5,6,147526,328736⟩,⟨5,6,147500,1312770⟩,⟨5,6,147480,528388⟩,⟨5,6,147460,263810⟩,⟨5,6,136832,16779336⟩,⟨5,6,136264,17825844⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok73 : f73.all verifyEntry = true := by decide +kernel
def f74 : List Entry := [⟨5,6,136256,2621700⟩,⟨5,6,133568,1049602⟩,⟨5,6,133265,2098440⟩,⟨5,6,133264,1576968⟩,⟨5,6,132544,17827844⟩,⟨5,6,132528,66112⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok74 : f74.all verifyEntry = true := by decide +kernel
def f75 : List Entry := [⟨5,6,132480,18882568⟩,⟨5,6,132480,16787492⟩,⟨5,6,132480,2625537⟩,⟨5,6,132272,16777282⟩,⟨5,6,132240,593928⟩,⟨5,6,132210,268501256⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok75 : f75.all verifyEntry = true := by decide +kernel
def f76 : List Entry := [⟨5,6,132208,528386⟩,⟨5,6,132192,34082818⟩,⟨5,6,131912,17833988⟩,⟨5,6,131908,528394⟩,⟨5,6,131904,1073807491⟩,⟨5,6,131654,33621024⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok76 : f76.all verifyEntry = true := by decide +kernel
def f77 : List Entry := [⟨5,6,67728,19398921⟩,⟨5,6,67200,1050626⟩,⟨5,6,67200,1048872⟩,⟨5,6,66180,33563936⟩,⟨5,6,66176,16779290⟩,⟨5,6,66120,20975618⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok77 : f77.all verifyEntry = true := by decide +kernel
def f78 : List Entry := [⟨5,6,66112,394273⟩,⟨5,6,66112,393528⟩,⟨5,6,6273,2097416⟩,⟨5,6,2200,532545⟩,⟨5,6,896,8394778⟩,⟨5,6,664,524576⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok78 : f78.all verifyEntry = true := by decide +kernel
def f79 : List Entry := [⟨5,6,644,402720⟩,⟨5,6,584,8405254⟩,⟨5,5,2147483654,532481⟩,⟨5,5,561154,1073741833⟩,⟨5,5,557328,2099201⟩,⟨5,5,557057,2163840⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok79 : f79.all verifyEntry = true := by decide +kernel
def f80 : List Entry := [⟨5,5,536640,1048964⟩,⟨5,5,533632,2099212⟩,⟨5,5,532864,35653641⟩,⟨5,5,532612,2097416⟩,⟨5,5,401536,2163744⟩,⟨5,5,147588,16777282⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok80 : f80.all verifyEntry = true := by decide +kernel
def f81 : List Entry := [⟨5,5,147588,66112⟩,⟨5,5,98948,2113537⟩,⟨5,5,98312,2099218⟩,⟨5,5,67728,537395721⟩,⟨5,5,67728,2097420⟩,⟨5,5,67728,2097417⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok81 : f81.all verifyEntry = true := by decide +kernel
def f82 : List Entry := [⟨5,5,384,8390145⟩,⟨5,5,282,536870977⟩,⟨4,6,2194,4169⟩,⟨4,6,644,16696⟩,⟨4,6,644,9282⟩,⟨4,6,644,1146⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok82 : f82.all verifyEntry = true := by decide +kernel
def f83 : List Entry := [⟨4,6,586,18484⟩,⟨4,6,280,4645⟩,⟨4,5,32792,4226⟩,⟨4,5,3024,1056⟩,⟨4,5,1664,33030⟩,⟨4,5,1664,8514⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok83 : f83.all verifyEntry = true := by decide +kernel
def f84 : List Entry := [⟨4,5,964,4106⟩,⟨4,5,596,1153⟩,⟨4,5,578,18468⟩,⟨4,5,390,8257⟩,⟨4,5,300,2192⟩,⟨4,5,296,7744⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok84 : f84.all verifyEntry = true := by decide +kernel
def f85 : List Entry := [⟨4,5,280,4258⟩,⟨4,5,152,2084⟩,⟨4,5,129,2676⟩,⟨4,4,32774,24577⟩,⟨4,4,6272,8216⟩,⟨4,4,576,2212⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok85 : f85.all verifyEntry = true := by decide +kernel
def f86 : List Entry := [⟨4,4,386,16904⟩,⟨4,4,280,4672⟩,⟨3,5,104,150⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ok86 : f86.all verifyEntry = true := by decide +kernel
def book := f0 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6 ++ f7 ++ f8 ++ f9 ++ f10 ++ f11 ++ f12 ++ f13 ++ f14 ++ f15 ++ f16 ++ f17 ++ f18 ++ f19 ++ f20 ++ f21 ++ f22 ++ f23 ++ f24 ++ f25 ++ f26 ++ f27 ++ f28 ++ f29 ++ f30 ++ f31 ++ f32 ++ f33 ++ f34 ++ f35 ++ f36 ++ f37 ++ f38 ++ f39 ++ f40 ++ f41 ++ f42 ++ f43 ++ f44 ++ f45 ++ f46 ++ f47 ++ f48 ++ f49 ++ f50 ++ f51 ++ f52 ++ f53 ++ f54 ++ f55 ++ f56 ++ f57 ++ f58 ++ f59 ++ f60 ++ f61 ++ f62 ++ f63 ++ f64 ++ f65 ++ f66 ++ f67 ++ f68 ++ f69 ++ f70 ++ f71 ++ f72 ++ f73 ++ f74 ++ f75 ++ f76 ++ f77 ++ f78 ++ f79 ++ f80 ++ f81 ++ f82 ++ f83 ++ f84 ++ f85 ++ f86
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid : book.all verifyEntry = true := by simp [book,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,ok48,ok49,ok50,ok51,ok52,ok53,ok54,ok55,ok56,ok57,ok58,ok59,ok60,ok61,ok62,ok63,ok64,ok65,ok66,ok67,ok68,ok69,ok70,ok71,ok72,ok73,ok74,ok75,ok76,ok77,ok78,ok79,ok80,ok81,ok82,ok83,ok84,ok85,ok86]
def entry (i : Nat) : Entry := book.getD i ⟨2,3,9,6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem usable (i : Nat) : refutes (entry i) := by
  apply entry_refutes
  apply List.all_eq_true.mp valid
  by_cases h : i < book.length
  · simp [entry,List.getD,List.getElem?_eq_getElem h]
  · have eq : entry i = ⟨2,3,9,6⟩ := by simp [entry,List.getD,h]
    rw [eq]
    exact List.mem_append_left _ (by simp [f0])
def check (k : Nat) (ws : List Nat) (i : Nat) (ps ns : List Nat) := cellFits k ws (entry i) ps ns
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_sound {k : Nat} {ws ps ns : List Nat} {i : Nat} (nd : ws.Nodup)
    (h : check k ws i ps ns = true) : ¬live bopP uopP M60 k ws.toFinset :=
  mapFits_sound nd (usable i) h
end Plan
end PEqualNP.Outside.V_meta_124947__k13.Small

namespace PEqualNP.Outside.V_meta_124947__k13.Small.Plan
abbrev VerifiedGroup := { xs : List Entry // xs.all verifyEntry = true }
def groupAt (i : Nat) : VerifiedGroup :=
  if i < 43 then if i < 21 then if i < 10 then if i < 5 then if i < 2 then if i < 1 then ⟨f0,ok0⟩ else ⟨f1,ok1⟩ else if i < 3 then ⟨f2,ok2⟩ else if i < 4 then ⟨f3,ok3⟩ else ⟨f4,ok4⟩ else if i < 7 then if i < 6 then ⟨f5,ok5⟩ else ⟨f6,ok6⟩ else if i < 8 then ⟨f7,ok7⟩ else if i < 9 then ⟨f8,ok8⟩ else ⟨f9,ok9⟩ else if i < 15 then if i < 12 then if i < 11 then ⟨f10,ok10⟩ else ⟨f11,ok11⟩ else if i < 13 then ⟨f12,ok12⟩ else if i < 14 then ⟨f13,ok13⟩ else ⟨f14,ok14⟩ else if i < 18 then if i < 16 then ⟨f15,ok15⟩ else if i < 17 then ⟨f16,ok16⟩ else ⟨f17,ok17⟩ else if i < 19 then ⟨f18,ok18⟩ else if i < 20 then ⟨f19,ok19⟩ else ⟨f20,ok20⟩ else if i < 32 then if i < 26 then if i < 23 then if i < 22 then ⟨f21,ok21⟩ else ⟨f22,ok22⟩ else if i < 24 then ⟨f23,ok23⟩ else if i < 25 then ⟨f24,ok24⟩ else ⟨f25,ok25⟩ else if i < 29 then if i < 27 then ⟨f26,ok26⟩ else if i < 28 then ⟨f27,ok27⟩ else ⟨f28,ok28⟩ else if i < 30 then ⟨f29,ok29⟩ else if i < 31 then ⟨f30,ok30⟩ else ⟨f31,ok31⟩ else if i < 37 then if i < 34 then if i < 33 then ⟨f32,ok32⟩ else ⟨f33,ok33⟩ else if i < 35 then ⟨f34,ok34⟩ else if i < 36 then ⟨f35,ok35⟩ else ⟨f36,ok36⟩ else if i < 40 then if i < 38 then ⟨f37,ok37⟩ else if i < 39 then ⟨f38,ok38⟩ else ⟨f39,ok39⟩ else if i < 41 then ⟨f40,ok40⟩ else if i < 42 then ⟨f41,ok41⟩ else ⟨f42,ok42⟩ else if i < 65 then if i < 54 then if i < 48 then if i < 45 then if i < 44 then ⟨f43,ok43⟩ else ⟨f44,ok44⟩ else if i < 46 then ⟨f45,ok45⟩ else if i < 47 then ⟨f46,ok46⟩ else ⟨f47,ok47⟩ else if i < 51 then if i < 49 then ⟨f48,ok48⟩ else if i < 50 then ⟨f49,ok49⟩ else ⟨f50,ok50⟩ else if i < 52 then ⟨f51,ok51⟩ else if i < 53 then ⟨f52,ok52⟩ else ⟨f53,ok53⟩ else if i < 59 then if i < 56 then if i < 55 then ⟨f54,ok54⟩ else ⟨f55,ok55⟩ else if i < 57 then ⟨f56,ok56⟩ else if i < 58 then ⟨f57,ok57⟩ else ⟨f58,ok58⟩ else if i < 62 then if i < 60 then ⟨f59,ok59⟩ else if i < 61 then ⟨f60,ok60⟩ else ⟨f61,ok61⟩ else if i < 63 then ⟨f62,ok62⟩ else if i < 64 then ⟨f63,ok63⟩ else ⟨f64,ok64⟩ else if i < 76 then if i < 70 then if i < 67 then if i < 66 then ⟨f65,ok65⟩ else ⟨f66,ok66⟩ else if i < 68 then ⟨f67,ok67⟩ else if i < 69 then ⟨f68,ok68⟩ else ⟨f69,ok69⟩ else if i < 73 then if i < 71 then ⟨f70,ok70⟩ else if i < 72 then ⟨f71,ok71⟩ else ⟨f72,ok72⟩ else if i < 74 then ⟨f73,ok73⟩ else if i < 75 then ⟨f74,ok74⟩ else ⟨f75,ok75⟩ else if i < 81 then if i < 78 then if i < 77 then ⟨f76,ok76⟩ else ⟨f77,ok77⟩ else if i < 79 then ⟨f78,ok78⟩ else if i < 80 then ⟨f79,ok79⟩ else ⟨f80,ok80⟩ else if i < 84 then if i < 82 then ⟨f81,ok81⟩ else if i < 83 then ⟨f82,ok82⟩ else ⟨f83,ok83⟩ else if i < 85 then ⟨f84,ok84⟩ else if i < 86 then ⟨f85,ok85⟩ else ⟨f86,ok86⟩
def quickEntry (i : Nat) : Entry := (groupAt (i/6)).val.getD (i % 6) (entry 0)
theorem quickEntry_refutes (i : Nat) : refutes (quickEntry i) := by
  let group := groupAt (i/6)
  by_cases h : i % 6 < group.val.length
  · have hm : group.val[i % 6] ∈ group.val := List.getElem_mem h
    have valid := entry_refutes (List.all_eq_true.mp group.property _ hm)
    simpa only [quickEntry,group,List.getD,List.getElem?_eq_getElem h,Option.getD_some] using valid
  · have eq : quickEntry i = entry 0 := by
      change group.val.getD _ _ = _
      simp [List.getD,h]
    rw [eq]; exact usable 0
def quickCheck (k : Nat) (ws : List Nat) (i : Nat) (ps ns : List Nat) :=
  cellFits k ws (quickEntry i) ps ns
theorem quickCheck_sound {k : Nat} {ws ps ns : List Nat} {i : Nat} (nd : ws.Nodup)
    (h : quickCheck k ws i ps ns = true) : ¬live bopP uopP M60 k ws.toFinset :=
  mapFits_sound nd (quickEntry_refutes i) h
end PEqualNP.Outside.V_meta_124947__k13.Small.Plan

namespace PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast.Clip
def lane36 (x : Nat) : Nat :=
  1 + ((x % 2) <<< 36) + (((x >>> 1) % 2) <<< 72) + (((x >>> 2) % 2) <<< 108) + (((x >>> 3) % 2) <<< 144) + (((x >>> 4) % 2) <<< 180)
def tab36 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31].map lane36
def emit (ranks : Nat → Nat) (width : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1, code, req =>
    let low := req &&& (4294967296 - req)
    (tab36.getD low.log2 0 <<< ranks (code % (1 <<< width))) ||| emit ranks width n (code >>> width) (req-low)
def pos36 (i : Nat) := ([0, 3, 4, 6, 9, 11, 13, 18, 19, 20, 21, 22, 24, 27, 28, 34] : List Nat).getD i 0
def neg36 (i : Nat) := ([1, 2, 5, 7, 8, 10, 12, 14, 15, 16, 17, 23, 25, 26, 29, 30, 31, 32, 33, 35] : List Nat).getD i 0
def packedFly (i : Nat) : Nat × Nat × Nat :=
  let v := receiptsAt i
  let id := v % 1024
  let e := Small.Plan.quickEntry id
  let p := positivesAt ((v >>> 10) % 2048)
  let n := negativesAt (v >>> 21)
  let out := emit pos36 4 (p % 16) (p >>> 4) e.positive ||| emit neg36 5 (n % 16) (n >>> 4) e.negative
  (id,e.vars,out)
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => (v % 68719476736) :: unpack n (v >>> 36)
def physical (i : Nat) :=
  let (id,m,v) := packedFly i
  (id,v % 68719476736,unpack m (v >>> 36))
def physicalIndex (i : Nat) := ([0, 320, 321, 20, 40, 322, 60, 323, 324, 80, 325, 100, 326, 120, 327, 328, 329, 330, 140, 160, 180, 200, 220, 331, 240, 332, 333, 260, 280, 334, 335, 336, 337, 338, 300, 339] : List Nat).getD i 0
def sparse (v : Nat) : Nat :=
  (List.range 36).foldl (fun acc i => if v.testBit i then acc ||| (1 <<< physicalIndex i) else acc) 0
def sparseFly (i : Nat) :=
  let (id,mask,cols) := physical i
  (id,sparse mask,cols.map sparse)
def laneSparse (x : Nat) : Nat :=
  1 + ((x % 2) <<< 340) + (((x >>> 1) % 2) <<< 680) + (((x >>> 2) % 2) <<< 1020) + (((x >>> 3) % 2) <<< 1360) + (((x >>> 4) % 2) <<< 1700)
def emitSparse (rank : Nat → Nat) (width : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1, code, req =>
    let low := req &&& (4294967296 - req)
    (laneSparse low.log2 <<< rank (code % (1 <<< width))) ||| emitSparse rank width n (code >>> width) (req-low)
def packedSparse (i : Nat) :=
  let v := receiptsAt i
  let id := v % 1024
  let e := Small.Plan.quickEntry id
  let p := positivesAt ((v >>> 10) % 2048)
  let n := negativesAt (v >>> 21)
  let out := emitSparse (fun u => 20*u) 4 (p % 16) (p >>> 4) e.positive |||
    emitSparse (fun u => 320+u) 5 (n % 16) (n >>> 4) e.negative
  (id,e.vars,out)
def unpackSparse : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => (v % (1 <<< 340)) :: unpackSparse n (v >>> 340)
def sparseDirect (i : Nat) :=
  let (id,m,v) := packedSparse i
  (id,v % (1 <<< 340),unpackSparse m (v >>> 340))
end PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast.Clip

namespace PEqualNP.Outside.V_meta_124947__k13.Small.Clip
def outMask : List (Nat × Nat) → Nat
  | [] => 0
  | (_,m)::rest => m ||| outMask rest
def tapsInside (sh : List (Nat × Nat)) (mask : Nat) := sh.all (fun p => mask.testBit p.1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem selected {sh : List (Nat × Nat)} {mask j : Nat} (hs : tapsInside sh mask = true)
    (hc : (outMask sh).testBit j = true) : mask.testBit (wIndex sh j) = true := by
  induction sh with
  | nil => simp [outMask] at hc
  | cons s sh ih =>
    obtain ⟨i,m⟩ := s
    simp only [tapsInside,List.all_cons,Bool.and_eq_true] at hs
    simp only [outMask,Nat.testBit_lor,Bool.or_eq_true] at hc
    by_cases e : m.testBit j = true
    · simpa [wIndex,e] using hs.1
    · exact (by simpa [wIndex,e] using ih hs.2 (hc.resolve_left e))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem selBit {sh : List (Nat × Nat)} {mask : Nat} (hs : tapsInside sh mask = true)
    (cover : outMask sh = M2) {j : Nat} (hj : j < 2*P) : mask.testBit (wIndex sh j) = true := by
  apply selected hs; rw [cover,testBit_M2]; exact decide_eq_true hj
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shuffle_clip {sh : List (Nat × Nat)} {mask : Nat} (hs : tapsInside sh mask = true)
    (cover : outMask sh = M2) (w : Nat) : wShuffle sh w = wShuffle sh (w &&& mask) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [wShuffle_bit,Nat.testBit_land]
  by_cases hi : i < 2*P
  · simp [hi,selBit hs cover hi]
  · simp [hi]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shuffle_mask {sh : List (Nat × Nat)} {mask : Nat} (hs : tapsInside sh mask = true)
    (cover : outMask sh = M2) : wShuffle sh mask = M2 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [wShuffle_bit,testBit_M2]
  by_cases hi : i < 2*P
  · simp [hi,selBit hs cover hi]
  · simp [hi]

def loop (mask : Nat) (patterns : List Nat) : List Nat → Nat → Bool
  | [],debt => debt == 0
  | w::ws,debt =>
    let z := w &&& mask
    if z == 0 || z == mask then loop mask patterns ws (debt-1)
    else patterns.contains z && loop mask patterns ws debt
def isDead (mask w : Nat) := (w &&& mask) == 0 || (w &&& mask) == mask
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem loop_spec {mask : Nat} {pats ws : List Nat} {debt : Nat} (h : loop mask pats ws debt = true) :
    debt ≤ (ws.filter (isDead mask)).length ∧ ∀ w ∈ ws, isDead mask w = true ∨ (w &&& mask) ∈ pats := by
  induction ws generalizing debt with
  | nil => simpa [loop] using h
  | cons w ws ih =>
    change (if isDead mask w then loop mask pats ws (debt-1) else pats.contains (w &&& mask) && loop mask pats ws debt) = true at h
    by_cases hd : isDead mask w = true
    · have t := ih (debt := debt-1) (by simpa only [hd,ite_true] using h)
      refine ⟨?_,?_⟩
      · simp [hd]; have ht := t.1; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inl hd
        · exact t.2 _ hx
    · have ff : isDead mask w = false := Bool.eq_false_iff.mpr hd
      simp only [ff,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.contains_iff_mem] at h
      have t := ih h.2
      refine ⟨by simpa [ff] using t.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inr h.1
      · exact t.2 _ hx
def clipCheck (mask : Nat) (patterns : List Nat) (k small : Nat) (ws : List Nat) :=
  loop mask patterns ws (k-small)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem clipCheck_sound {k ws mask pats small av} {f : Nat → Nat}
    (hf : Restriction f) (stable : ∀ w, f w = f (w &&& mask))
    (zero : f 0 = 0) (full : f mask = M2)
    (images : ∀ p ∈ pats, f p ∈ av) (ref : ¬build bopP uopP M60 small av)
    (nd : ws.Nodup) (h : clipCheck mask pats k small ws = true) : ¬live bopP uopP M60 k ws.toFinset := by
  intro hl
  have ⟨cnt,all⟩ := loop_spec h
  have hd (w : Nat) (v : isDead mask w = true) : Dead (f w) := by
    simp only [isDead,Bool.or_eq_true,beq_iff_eq] at v
    rw [stable]
    rcases v with a|a
    · exact Or.inl (congrArg f a |>.trans zero)
    · exact Or.inr (congrArg f a |>.trans full)
  obtain ⟨j,bound,hb⟩ := restrict_live hf hl
  have count : (ws.filter (isDead mask)).length ≤ (ws.filter (fun w => decide (Dead (f w)))).length := by
    simp only [←List.countP_eq_length_filter]
    exact List.countP_mono_left (fun w _ hw => decide_eq_true (hd w hw))
  rw [lost_eq_length nd] at bound
  have poolSub : pool f ws.toFinset ⊆ av := by
    intro z hz
    obtain ⟨hm,alive⟩ := Finset.mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    have inside := (all x (List.mem_toFinset.mp hx)).resolve_left (fun h0 => alive (hd x h0))
    exact (stable x) ▸ images (x &&& mask) inside
  exact ref (build_mono (build_sub poolSub hb) (by omega))
def prepared (e : Entry) (sh : List (Nat × Nat)) (mask : Nat) (pats : List Nat) :=
  wSafe sh && tapsInside sh mask && (outMask sh == M2) &&
  pats.all (fun p => (bank e.vars e.positive e.negative).contains (wShuffle sh p))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prepared_sound {e sh mask pats ws k} (v : refutes e) (ready : prepared e sh mask pats = true)
    (nd : ws.Nodup) (h : clipCheck mask pats k e.gates ws = true) : ¬live bopP uopP M60 k ws.toFinset := by
  simp only [prepared,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ready
  exact clipCheck_sound (wShuffle_hom (wSafe_valid ready.1.1.1)) (shuffle_clip ready.1.1.2 ready.1.2)
    (wShuffle_zero sh) (shuffle_mask ready.1.1.2 ready.1.2)
    (fun p hp => List.mem_toFinset.mpr (ready.2 p hp)) v nd h
end PEqualNP.Outside.V_meta_124947__k13.Small.Clip

namespace PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast
def bankInfo (i : Nat) := Clip.sparseDirect i
def basis (i : Nat) := Small.Plan.quickEntry (receiptsAt i % 1024)
def shape (i : Nat) :=
  let src := rcpt i
  Small.shuffleCode (src.2.1.map (fun c => Small.posIndex.getD c 640))
    (src.2.2.map (fun c => Small.negIndex.getD c 640))
def ready (i : Nat) :=
  let v := bankInfo i
  Small.Clip.prepared (basis i) (shape i) v.2.1 v.2.2
def receipt (i k _u : Nat) (ws : List Nat) : Bool :=
  let v := bankInfo i
  decide (i < 3258) && Small.Clip.clipCheck v.2.1 v.2.2 k (basis i).gates ws
def data := makeData receipt
theorem receipt_sound (cert : ∀ i < 3258, ready i = true) (i k u : Nat) (ws : List Nat) (nd : ws.Nodup)
    (hit : data.receipt i k u ws = true) : Reject k u ws := by
  change (decide (i < 3258) && _) = true at hit
  have s := Bool.and_eq_true_iff.mp hit
  intro h
  exact Small.Clip.prepared_sound (Small.Plan.quickEntry_refutes _) (cert _ (of_decide_eq_true s.1)) nd s.2 (eraseCount h)
def segment (f : Nat → Bool) (start n : Nat) : Bool := (List.range n).all (fun j => f (start+j))
theorem segment_for {f : Nat → Bool} {start n : Nat} (s : segment f start n = true) (j : Nat)
    (lo : start ≤ j) (hi : j < start+n) : f j = true := by
  have hm : j-start ∈ List.range n := List.mem_range.mpr (by omega)
  have e := List.all_eq_true.mp s (j-start) hm
  simpa only [show start+(j-start) = j by omega] using e
theorem joinSegment {f : Nat → Bool} {start n m : Nat}
    (a : segment f start n = true) (b : segment f (start+n) m = true) : segment f start (n+m) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  by_cases hl : j < n
  · exact segment_for a _ (by omega) (by omega)
  · exact segment_for b _ (by omega) (by omega)
def branch := valid data
def tops := repKeys.all (fun a => accept data data.length 12 1 (stockOf a))
theorem sufficient (rs : segment ready 0 3258 = true) (bs : segment branch 0 1903 = true)
    (top : tops = true) (a : Nat) (ha : a ∈ repKeys) : ¬countedLive bopP uopP M60 12 1 (stockOf a).toFinset := by
  have receiptsValid (i : Nat) (hi : i < 3258) := segment_for rs i (Nat.zero_le i) hi
  have branchValid (i : Nat) (hi : i < data.length) : valid data i = true :=
    segment_for bs i (Nat.zero_le i) (by change i < 1903 at hi; omega)
  have allND : repKeys.all (fun t => decide (stockOf t).Nodup) = true := by decide +kernel
  apply accept_sound (receipt_sound receiptsValid) (of_decide_eq_true (List.all_eq_true.mp allND a ha))
    (fun j hj => valid_sound (receipt_sound receiptsValid) branchValid j hj) (List.all_eq_true.mp top a ha)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r0 : segment ready 0 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r32 : segment ready 32 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r64 : segment ready 64 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r96 : segment ready 96 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r128 : segment ready 128 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r160 : segment ready 160 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r192 : segment ready 192 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r224 : segment ready 224 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r256 : segment ready 256 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r288 : segment ready 288 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r320 : segment ready 320 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r352 : segment ready 352 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r384 : segment ready 384 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r416 : segment ready 416 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r448 : segment ready 448 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r480 : segment ready 480 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r512 : segment ready 512 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r544 : segment ready 544 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r576 : segment ready 576 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r608 : segment ready 608 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r640 : segment ready 640 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r672 : segment ready 672 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r704 : segment ready 704 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r736 : segment ready 736 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r768 : segment ready 768 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r800 : segment ready 800 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r832 : segment ready 832 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r864 : segment ready 864 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r896 : segment ready 896 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r928 : segment ready 928 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r960 : segment ready 960 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r992 : segment ready 992 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1024 : segment ready 1024 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1056 : segment ready 1056 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1088 : segment ready 1088 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1120 : segment ready 1120 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1152 : segment ready 1152 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1184 : segment ready 1184 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1216 : segment ready 1216 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1248 : segment ready 1248 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1280 : segment ready 1280 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1312 : segment ready 1312 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1344 : segment ready 1344 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1376 : segment ready 1376 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1408 : segment ready 1408 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1440 : segment ready 1440 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1472 : segment ready 1472 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1504 : segment ready 1504 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1536 : segment ready 1536 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1568 : segment ready 1568 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1600 : segment ready 1600 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1632 : segment ready 1632 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1664 : segment ready 1664 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1696 : segment ready 1696 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1728 : segment ready 1728 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1760 : segment ready 1760 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1792 : segment ready 1792 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1824 : segment ready 1824 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1856 : segment ready 1856 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1888 : segment ready 1888 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1920 : segment ready 1920 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1952 : segment ready 1952 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r1984 : segment ready 1984 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2016 : segment ready 2016 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2048 : segment ready 2048 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2080 : segment ready 2080 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2112 : segment ready 2112 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2144 : segment ready 2144 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2176 : segment ready 2176 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2208 : segment ready 2208 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2240 : segment ready 2240 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2272 : segment ready 2272 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2304 : segment ready 2304 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2336 : segment ready 2336 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2368 : segment ready 2368 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2400 : segment ready 2400 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2432 : segment ready 2432 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2464 : segment ready 2464 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2496 : segment ready 2496 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2528 : segment ready 2528 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2560 : segment ready 2560 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2592 : segment ready 2592 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2624 : segment ready 2624 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2656 : segment ready 2656 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2688 : segment ready 2688 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2720 : segment ready 2720 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2752 : segment ready 2752 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2784 : segment ready 2784 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2816 : segment ready 2816 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2848 : segment ready 2848 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2880 : segment ready 2880 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2912 : segment ready 2912 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2944 : segment ready 2944 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r2976 : segment ready 2976 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3008 : segment ready 3008 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3040 : segment ready 3040 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3072 : segment ready 3072 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3104 : segment ready 3104 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3136 : segment ready 3136 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3168 : segment ready 3168 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3200 : segment ready 3200 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r3232 : segment ready 3232 26 = true := by decide +kernel
lemma rg2x0 : segment ready 0 256 = true := (@joinSegment ready 0 128 128 (@joinSegment ready 0 64 64 (@joinSegment ready 0 32 32 r0 r32) (@joinSegment ready 64 32 32 r64 r96)) (@joinSegment ready 128 64 64 (@joinSegment ready 128 32 32 r128 r160) (@joinSegment ready 192 32 32 r192 r224)))
lemma rg2x256 : segment ready 256 256 = true := (@joinSegment ready 256 128 128 (@joinSegment ready 256 64 64 (@joinSegment ready 256 32 32 r256 r288) (@joinSegment ready 320 32 32 r320 r352)) (@joinSegment ready 384 64 64 (@joinSegment ready 384 32 32 r384 r416) (@joinSegment ready 448 32 32 r448 r480)))
lemma rg2x512 : segment ready 512 256 = true := (@joinSegment ready 512 128 128 (@joinSegment ready 512 64 64 (@joinSegment ready 512 32 32 r512 r544) (@joinSegment ready 576 32 32 r576 r608)) (@joinSegment ready 640 64 64 (@joinSegment ready 640 32 32 r640 r672) (@joinSegment ready 704 32 32 r704 r736)))
lemma rg2x768 : segment ready 768 256 = true := (@joinSegment ready 768 128 128 (@joinSegment ready 768 64 64 (@joinSegment ready 768 32 32 r768 r800) (@joinSegment ready 832 32 32 r832 r864)) (@joinSegment ready 896 64 64 (@joinSegment ready 896 32 32 r896 r928) (@joinSegment ready 960 32 32 r960 r992)))
lemma rg2x1024 : segment ready 1024 256 = true := (@joinSegment ready 1024 128 128 (@joinSegment ready 1024 64 64 (@joinSegment ready 1024 32 32 r1024 r1056) (@joinSegment ready 1088 32 32 r1088 r1120)) (@joinSegment ready 1152 64 64 (@joinSegment ready 1152 32 32 r1152 r1184) (@joinSegment ready 1216 32 32 r1216 r1248)))
lemma rg2x1280 : segment ready 1280 256 = true := (@joinSegment ready 1280 128 128 (@joinSegment ready 1280 64 64 (@joinSegment ready 1280 32 32 r1280 r1312) (@joinSegment ready 1344 32 32 r1344 r1376)) (@joinSegment ready 1408 64 64 (@joinSegment ready 1408 32 32 r1408 r1440) (@joinSegment ready 1472 32 32 r1472 r1504)))
lemma rg2x1536 : segment ready 1536 256 = true := (@joinSegment ready 1536 128 128 (@joinSegment ready 1536 64 64 (@joinSegment ready 1536 32 32 r1536 r1568) (@joinSegment ready 1600 32 32 r1600 r1632)) (@joinSegment ready 1664 64 64 (@joinSegment ready 1664 32 32 r1664 r1696) (@joinSegment ready 1728 32 32 r1728 r1760)))
lemma rg2x1792 : segment ready 1792 256 = true := (@joinSegment ready 1792 128 128 (@joinSegment ready 1792 64 64 (@joinSegment ready 1792 32 32 r1792 r1824) (@joinSegment ready 1856 32 32 r1856 r1888)) (@joinSegment ready 1920 64 64 (@joinSegment ready 1920 32 32 r1920 r1952) (@joinSegment ready 1984 32 32 r1984 r2016)))
lemma rg2x2048 : segment ready 2048 256 = true := (@joinSegment ready 2048 128 128 (@joinSegment ready 2048 64 64 (@joinSegment ready 2048 32 32 r2048 r2080) (@joinSegment ready 2112 32 32 r2112 r2144)) (@joinSegment ready 2176 64 64 (@joinSegment ready 2176 32 32 r2176 r2208) (@joinSegment ready 2240 32 32 r2240 r2272)))
lemma rg2x2304 : segment ready 2304 256 = true := (@joinSegment ready 2304 128 128 (@joinSegment ready 2304 64 64 (@joinSegment ready 2304 32 32 r2304 r2336) (@joinSegment ready 2368 32 32 r2368 r2400)) (@joinSegment ready 2432 64 64 (@joinSegment ready 2432 32 32 r2432 r2464) (@joinSegment ready 2496 32 32 r2496 r2528)))
lemma rg2x2560 : segment ready 2560 256 = true := (@joinSegment ready 2560 128 128 (@joinSegment ready 2560 64 64 (@joinSegment ready 2560 32 32 r2560 r2592) (@joinSegment ready 2624 32 32 r2624 r2656)) (@joinSegment ready 2688 64 64 (@joinSegment ready 2688 32 32 r2688 r2720) (@joinSegment ready 2752 32 32 r2752 r2784)))
lemma rg2x2816 : segment ready 2816 256 = true := (@joinSegment ready 2816 128 128 (@joinSegment ready 2816 64 64 (@joinSegment ready 2816 32 32 r2816 r2848) (@joinSegment ready 2880 32 32 r2880 r2912)) (@joinSegment ready 2944 64 64 (@joinSegment ready 2944 32 32 r2944 r2976) (@joinSegment ready 3008 32 32 r3008 r3040)))
lemma rg2x3072 : segment ready 3072 186 = true := (@joinSegment ready 3072 128 58 (@joinSegment ready 3072 64 64 (@joinSegment ready 3072 32 32 r3072 r3104) (@joinSegment ready 3136 32 32 r3136 r3168)) (@joinSegment ready 3200 32 26 r3200 r3232))
lemma rg5x0 : segment ready 0 2048 = true := (@joinSegment ready 0 1024 1024 (@joinSegment ready 0 512 512 (@joinSegment ready 0 256 256 rg2x0 rg2x256) (@joinSegment ready 512 256 256 rg2x512 rg2x768)) (@joinSegment ready 1024 512 512 (@joinSegment ready 1024 256 256 rg2x1024 rg2x1280) (@joinSegment ready 1536 256 256 rg2x1536 rg2x1792)))
lemma rg5x2048 : segment ready 2048 1210 = true := (@joinSegment ready 2048 1024 186 (@joinSegment ready 2048 512 512 (@joinSegment ready 2048 256 256 rg2x2048 rg2x2304) (@joinSegment ready 2560 256 256 rg2x2560 rg2x2816)) rg2x3072)
theorem readyChecked : segment ready 0 3258 = true := (@joinSegment ready 0 2048 1210 rg5x0 rg5x2048)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b0 : segment branch 0 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b12 : segment branch 12 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b24 : segment branch 24 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b36 : segment branch 36 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b48 : segment branch 48 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b60 : segment branch 60 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b72 : segment branch 72 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b84 : segment branch 84 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b96 : segment branch 96 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b108 : segment branch 108 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b120 : segment branch 120 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b132 : segment branch 132 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b144 : segment branch 144 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b156 : segment branch 156 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b168 : segment branch 168 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b180 : segment branch 180 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b192 : segment branch 192 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b204 : segment branch 204 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b216 : segment branch 216 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b228 : segment branch 228 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b240 : segment branch 240 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b252 : segment branch 252 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b264 : segment branch 264 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b276 : segment branch 276 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b288 : segment branch 288 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b300 : segment branch 300 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b312 : segment branch 312 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b324 : segment branch 324 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b336 : segment branch 336 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b348 : segment branch 348 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b360 : segment branch 360 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b372 : segment branch 372 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b384 : segment branch 384 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b396 : segment branch 396 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b408 : segment branch 408 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b420 : segment branch 420 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b432 : segment branch 432 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b444 : segment branch 444 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b456 : segment branch 456 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b468 : segment branch 468 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b480 : segment branch 480 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b492 : segment branch 492 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b504 : segment branch 504 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b516 : segment branch 516 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b528 : segment branch 528 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b540 : segment branch 540 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b552 : segment branch 552 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b564 : segment branch 564 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b576 : segment branch 576 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b588 : segment branch 588 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b600 : segment branch 600 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b612 : segment branch 612 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b624 : segment branch 624 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b636 : segment branch 636 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b648 : segment branch 648 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b660 : segment branch 660 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b672 : segment branch 672 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b684 : segment branch 684 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b696 : segment branch 696 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b708 : segment branch 708 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b720 : segment branch 720 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b732 : segment branch 732 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b744 : segment branch 744 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b756 : segment branch 756 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b768 : segment branch 768 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b780 : segment branch 780 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b792 : segment branch 792 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b804 : segment branch 804 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b816 : segment branch 816 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b828 : segment branch 828 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b840 : segment branch 840 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b852 : segment branch 852 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b864 : segment branch 864 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b876 : segment branch 876 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b888 : segment branch 888 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b900 : segment branch 900 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b912 : segment branch 912 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b924 : segment branch 924 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b936 : segment branch 936 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b948 : segment branch 948 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b960 : segment branch 960 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b972 : segment branch 972 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b984 : segment branch 984 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b996 : segment branch 996 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1008 : segment branch 1008 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1020 : segment branch 1020 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1032 : segment branch 1032 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1044 : segment branch 1044 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1056 : segment branch 1056 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1068 : segment branch 1068 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1080 : segment branch 1080 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1092 : segment branch 1092 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1104 : segment branch 1104 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1116 : segment branch 1116 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1128 : segment branch 1128 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1140 : segment branch 1140 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1152 : segment branch 1152 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1164 : segment branch 1164 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1176 : segment branch 1176 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1188 : segment branch 1188 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1200 : segment branch 1200 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1212 : segment branch 1212 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1224 : segment branch 1224 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1236 : segment branch 1236 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1248 : segment branch 1248 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1260 : segment branch 1260 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1272 : segment branch 1272 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1284 : segment branch 1284 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1296 : segment branch 1296 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1308 : segment branch 1308 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1320 : segment branch 1320 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1332 : segment branch 1332 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1344 : segment branch 1344 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1356 : segment branch 1356 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1368 : segment branch 1368 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1380 : segment branch 1380 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1392 : segment branch 1392 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1404 : segment branch 1404 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1416 : segment branch 1416 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1428 : segment branch 1428 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1440 : segment branch 1440 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1452 : segment branch 1452 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1464 : segment branch 1464 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1476 : segment branch 1476 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1488 : segment branch 1488 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1500 : segment branch 1500 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1512 : segment branch 1512 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1524 : segment branch 1524 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1536 : segment branch 1536 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1548 : segment branch 1548 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1560 : segment branch 1560 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1572 : segment branch 1572 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1584 : segment branch 1584 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1596 : segment branch 1596 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1608 : segment branch 1608 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1620 : segment branch 1620 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1632 : segment branch 1632 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1644 : segment branch 1644 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1656 : segment branch 1656 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1668 : segment branch 1668 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1680 : segment branch 1680 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1692 : segment branch 1692 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1704 : segment branch 1704 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1716 : segment branch 1716 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1728 : segment branch 1728 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1740 : segment branch 1740 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1752 : segment branch 1752 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1764 : segment branch 1764 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1776 : segment branch 1776 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1788 : segment branch 1788 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1800 : segment branch 1800 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1812 : segment branch 1812 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1824 : segment branch 1824 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1836 : segment branch 1836 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1848 : segment branch 1848 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1860 : segment branch 1860 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1872 : segment branch 1872 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1884 : segment branch 1884 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1896 : segment branch 1896 7 = true := by decide +kernel
lemma bg2x0 : segment branch 0 96 = true := (@joinSegment branch 0 48 48 (@joinSegment branch 0 24 24 (@joinSegment branch 0 12 12 b0 b12) (@joinSegment branch 24 12 12 b24 b36)) (@joinSegment branch 48 24 24 (@joinSegment branch 48 12 12 b48 b60) (@joinSegment branch 72 12 12 b72 b84)))
lemma bg2x96 : segment branch 96 96 = true := (@joinSegment branch 96 48 48 (@joinSegment branch 96 24 24 (@joinSegment branch 96 12 12 b96 b108) (@joinSegment branch 120 12 12 b120 b132)) (@joinSegment branch 144 24 24 (@joinSegment branch 144 12 12 b144 b156) (@joinSegment branch 168 12 12 b168 b180)))
lemma bg2x192 : segment branch 192 96 = true := (@joinSegment branch 192 48 48 (@joinSegment branch 192 24 24 (@joinSegment branch 192 12 12 b192 b204) (@joinSegment branch 216 12 12 b216 b228)) (@joinSegment branch 240 24 24 (@joinSegment branch 240 12 12 b240 b252) (@joinSegment branch 264 12 12 b264 b276)))
lemma bg2x288 : segment branch 288 96 = true := (@joinSegment branch 288 48 48 (@joinSegment branch 288 24 24 (@joinSegment branch 288 12 12 b288 b300) (@joinSegment branch 312 12 12 b312 b324)) (@joinSegment branch 336 24 24 (@joinSegment branch 336 12 12 b336 b348) (@joinSegment branch 360 12 12 b360 b372)))
lemma bg2x384 : segment branch 384 96 = true := (@joinSegment branch 384 48 48 (@joinSegment branch 384 24 24 (@joinSegment branch 384 12 12 b384 b396) (@joinSegment branch 408 12 12 b408 b420)) (@joinSegment branch 432 24 24 (@joinSegment branch 432 12 12 b432 b444) (@joinSegment branch 456 12 12 b456 b468)))
lemma bg2x480 : segment branch 480 96 = true := (@joinSegment branch 480 48 48 (@joinSegment branch 480 24 24 (@joinSegment branch 480 12 12 b480 b492) (@joinSegment branch 504 12 12 b504 b516)) (@joinSegment branch 528 24 24 (@joinSegment branch 528 12 12 b528 b540) (@joinSegment branch 552 12 12 b552 b564)))
lemma bg2x576 : segment branch 576 96 = true := (@joinSegment branch 576 48 48 (@joinSegment branch 576 24 24 (@joinSegment branch 576 12 12 b576 b588) (@joinSegment branch 600 12 12 b600 b612)) (@joinSegment branch 624 24 24 (@joinSegment branch 624 12 12 b624 b636) (@joinSegment branch 648 12 12 b648 b660)))
lemma bg2x672 : segment branch 672 96 = true := (@joinSegment branch 672 48 48 (@joinSegment branch 672 24 24 (@joinSegment branch 672 12 12 b672 b684) (@joinSegment branch 696 12 12 b696 b708)) (@joinSegment branch 720 24 24 (@joinSegment branch 720 12 12 b720 b732) (@joinSegment branch 744 12 12 b744 b756)))
lemma bg2x768 : segment branch 768 96 = true := (@joinSegment branch 768 48 48 (@joinSegment branch 768 24 24 (@joinSegment branch 768 12 12 b768 b780) (@joinSegment branch 792 12 12 b792 b804)) (@joinSegment branch 816 24 24 (@joinSegment branch 816 12 12 b816 b828) (@joinSegment branch 840 12 12 b840 b852)))
lemma bg2x864 : segment branch 864 96 = true := (@joinSegment branch 864 48 48 (@joinSegment branch 864 24 24 (@joinSegment branch 864 12 12 b864 b876) (@joinSegment branch 888 12 12 b888 b900)) (@joinSegment branch 912 24 24 (@joinSegment branch 912 12 12 b912 b924) (@joinSegment branch 936 12 12 b936 b948)))
lemma bg2x960 : segment branch 960 96 = true := (@joinSegment branch 960 48 48 (@joinSegment branch 960 24 24 (@joinSegment branch 960 12 12 b960 b972) (@joinSegment branch 984 12 12 b984 b996)) (@joinSegment branch 1008 24 24 (@joinSegment branch 1008 12 12 b1008 b1020) (@joinSegment branch 1032 12 12 b1032 b1044)))
lemma bg2x1056 : segment branch 1056 96 = true := (@joinSegment branch 1056 48 48 (@joinSegment branch 1056 24 24 (@joinSegment branch 1056 12 12 b1056 b1068) (@joinSegment branch 1080 12 12 b1080 b1092)) (@joinSegment branch 1104 24 24 (@joinSegment branch 1104 12 12 b1104 b1116) (@joinSegment branch 1128 12 12 b1128 b1140)))
lemma bg2x1152 : segment branch 1152 96 = true := (@joinSegment branch 1152 48 48 (@joinSegment branch 1152 24 24 (@joinSegment branch 1152 12 12 b1152 b1164) (@joinSegment branch 1176 12 12 b1176 b1188)) (@joinSegment branch 1200 24 24 (@joinSegment branch 1200 12 12 b1200 b1212) (@joinSegment branch 1224 12 12 b1224 b1236)))
lemma bg2x1248 : segment branch 1248 96 = true := (@joinSegment branch 1248 48 48 (@joinSegment branch 1248 24 24 (@joinSegment branch 1248 12 12 b1248 b1260) (@joinSegment branch 1272 12 12 b1272 b1284)) (@joinSegment branch 1296 24 24 (@joinSegment branch 1296 12 12 b1296 b1308) (@joinSegment branch 1320 12 12 b1320 b1332)))
lemma bg2x1344 : segment branch 1344 96 = true := (@joinSegment branch 1344 48 48 (@joinSegment branch 1344 24 24 (@joinSegment branch 1344 12 12 b1344 b1356) (@joinSegment branch 1368 12 12 b1368 b1380)) (@joinSegment branch 1392 24 24 (@joinSegment branch 1392 12 12 b1392 b1404) (@joinSegment branch 1416 12 12 b1416 b1428)))
lemma bg2x1440 : segment branch 1440 96 = true := (@joinSegment branch 1440 48 48 (@joinSegment branch 1440 24 24 (@joinSegment branch 1440 12 12 b1440 b1452) (@joinSegment branch 1464 12 12 b1464 b1476)) (@joinSegment branch 1488 24 24 (@joinSegment branch 1488 12 12 b1488 b1500) (@joinSegment branch 1512 12 12 b1512 b1524)))
lemma bg2x1536 : segment branch 1536 96 = true := (@joinSegment branch 1536 48 48 (@joinSegment branch 1536 24 24 (@joinSegment branch 1536 12 12 b1536 b1548) (@joinSegment branch 1560 12 12 b1560 b1572)) (@joinSegment branch 1584 24 24 (@joinSegment branch 1584 12 12 b1584 b1596) (@joinSegment branch 1608 12 12 b1608 b1620)))
lemma bg2x1632 : segment branch 1632 96 = true := (@joinSegment branch 1632 48 48 (@joinSegment branch 1632 24 24 (@joinSegment branch 1632 12 12 b1632 b1644) (@joinSegment branch 1656 12 12 b1656 b1668)) (@joinSegment branch 1680 24 24 (@joinSegment branch 1680 12 12 b1680 b1692) (@joinSegment branch 1704 12 12 b1704 b1716)))
lemma bg2x1728 : segment branch 1728 96 = true := (@joinSegment branch 1728 48 48 (@joinSegment branch 1728 24 24 (@joinSegment branch 1728 12 12 b1728 b1740) (@joinSegment branch 1752 12 12 b1752 b1764)) (@joinSegment branch 1776 24 24 (@joinSegment branch 1776 12 12 b1776 b1788) (@joinSegment branch 1800 12 12 b1800 b1812)))
lemma bg2x1824 : segment branch 1824 79 = true := (@joinSegment branch 1824 48 31 (@joinSegment branch 1824 24 24 (@joinSegment branch 1824 12 12 b1824 b1836) (@joinSegment branch 1848 12 12 b1848 b1860)) (@joinSegment branch 1872 24 7 (@joinSegment branch 1872 12 12 b1872 b1884) b1896))
lemma bg5x0 : segment branch 0 768 = true := (@joinSegment branch 0 384 384 (@joinSegment branch 0 192 192 (@joinSegment branch 0 96 96 bg2x0 bg2x96) (@joinSegment branch 192 96 96 bg2x192 bg2x288)) (@joinSegment branch 384 192 192 (@joinSegment branch 384 96 96 bg2x384 bg2x480) (@joinSegment branch 576 96 96 bg2x576 bg2x672)))
lemma bg5x768 : segment branch 768 768 = true := (@joinSegment branch 768 384 384 (@joinSegment branch 768 192 192 (@joinSegment branch 768 96 96 bg2x768 bg2x864) (@joinSegment branch 960 96 96 bg2x960 bg2x1056)) (@joinSegment branch 1152 192 192 (@joinSegment branch 1152 96 96 bg2x1152 bg2x1248) (@joinSegment branch 1344 96 96 bg2x1344 bg2x1440)))
theorem branchChecked : segment branch 0 1903 = true := (@joinSegment branch 0 1536 367 (@joinSegment branch 0 768 768 bg5x0 bg5x768) (@joinSegment branch 1536 192 175 (@joinSegment branch 1536 96 96 bg2x1536 bg2x1632) (@joinSegment branch 1728 96 79 bg2x1728 bg2x1824)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem topsChecked : tops = true := by decide +kernel
end PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast

namespace PEqualNP.Outside.V_meta_124947__k13
def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or,[5,0]⟩,⟨.or,[11,2]⟩,⟨.or,[5,13]⟩,⟨.not,[14]⟩,⟨.or,[3,6]⟩,⟨.or,[12,4]⟩,⟨.or,[15,1]⟩,⟨.or,[9,13]⟩,⟨.or,[16,19]⟩,⟨.or,[7,18]⟩,⟨.and,[10,17]⟩,⟨.and,[20,21]⟩,⟨.or,[22,23]⟩],24⟩

theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel

theorem upperNot : PEqualNP.NotBracket.notCount upperCircuit ≤ 1 := by
  decide +kernel

theorem upperSize : upperCircuit.size ≤ 13 := by
  decide +kernel

theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel

theorem upperVerified : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C :=
  ⟨upperCircuit, upperFan, upperBack, upperNot, upperSize, upperRep⟩
end PEqualNP.Outside.V_meta_124947__k13

theorem PEqualNP.Outside.V_meta_124947__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124947__k13.upperVerified, ?_⟩
  intro C hF _hread hN hR
  exact PEqualNP.Outside.V_meta_124947__k13.allCountedAtLeast (PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast.sufficient
    PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast.readyChecked PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast.branchChecked PEqualNP.Outside.V_meta_124947__k13.WithNot.FullDag.GraphFast.topsChecked) C hF hN hR
