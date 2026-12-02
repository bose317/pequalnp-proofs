import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124955__k14.Search


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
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
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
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
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

def sliceOK {α : Type} (l : List α) (f : α → Bool) (j n : Nat) : Prop :=
  ((l.drop j).take n).all f = true
instance {α : Type} (l : List α) (f : α → Bool) (j n : Nat) : Decidable (sliceOK l f j n) :=
  inferInstanceAs (Decidable (((l.drop j).take n).all f = true))
theorem joinSlice {α : Type} {l : List α} {f : α → Bool} {j n : Nat}
    (h : sliceOK l f j n) (tail : (l.drop (j+n)).all f = true) : (l.drop j).all f = true :=
  all_next l f j n h tail

theorem endSlices {α : Type} {l : List α} {f : α → Bool} {j : Nat} (h : l.length ≤ j) :
    (l.drop j).all f = true := by rw [List.drop_eq_nil_of_le h]; rfl
theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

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

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))

namespace ReadOnce605
structure Witness where
  a : Nat
  b : Nat
  p : Nat
  n : Nat
  m1 : Nat
  q1 : Nat
  m2 : Nat
  q2 : Nat

def onlyWire (ws : List W) (a p n : Nat) : Bool :=
  ws.all fun w => Nat.beq w.tt a || !(w.tt.testBit p && !w.tt.testBit n)

def validate (t : Nat) (ws : List W) (w : Witness) : Bool :=
  !(Nat.beq w.a w.b) && t.testBit w.p && !t.testBit w.n &&
  !t.testBit w.m1 && t.testBit w.q1 && !t.testBit w.m2 && t.testBit w.q2 &&
  onlyWire ws w.a w.p w.m1 && onlyWire ws w.a w.q1 w.n &&
  onlyWire ws w.b w.p w.m2 && onlyWire ws w.b w.q2 w.n

structure Layout where
  width : Nat
  low : Nat
  high : Nat
  col : Nat
  rowLut : Nat
  colLut : Nat
  height : Nat

def atlas (m : Nat) : Layout := if m == 0x3fffffff then ⟨0x12,0x3ffff,0x800020000800020000800020000800020000800020000800020000,0x40001000040001000040001000040001000040001000040001,0x6d655038c2c92050c0,0x75c6996175134913cd287184081,0xc⟩ else if m == 8255455 then ⟨0xb,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x1655038c2480c0,0x144d23cd287184081,0x9⟩ else if m == 0x3cf3cf3c then ⟨0xa,0x3ff,0x8020080200802008020080200,0x40100401004010040100401,0x6d655038b248143,0x75c6975113ca102,0xa⟩ else if m == 7722845 then ⟨0x7,0x7f,0x4081020408102040,0x102040810204081,0x1655038c2480c0,0x1448f286102,0x9⟩ else if m == 14114165 then ⟨0x8,0xff,0x8080808080808080,0x101010101010101,0x59038c2c8140,0x5d4491286102,0x8⟩ else if m == 0x7c07df7df then ⟨0xe,0x3fff,0x200080020008002000800200080020008002000,0x100040010004001000400100040010004001,0x2279655038c2480c0,0x8607d44d23cd287184081,0xb⟩ else if m == 0xd40d75d75 then ⟨0xa,0x3ff,0x8020080200802008020080200,0x40100401004010040100401,0x89e59038c2c8140,0x8e05d4491286102,0xa⟩ else if m == 0x7c07df01f then ⟨0xb,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x2279655038c0c0,0x2181f51348f344081,0x9⟩ else if m == 12516335 then ⟨0xb,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x1538c2c92050c0,0x175134913cd1c6081,0x9⟩ else ⟨0,0,0,0,0,0,0⟩

structure Mark where
  tt : Nat
  mask : Nat
  rows : Nat
  cols : Nat

def rowCol (c : Layout) (q : Nat) : Nat :=
  stT (Nat.lor q (q >>> c.width)) fun a =>
  stT (Nat.lor a (a >>> (2*c.width))) fun b =>
  stT (Nat.lor b (b >>> (4*c.width))) fun d =>
  Nat.land (if Nat.ble c.height 8 then d else Nat.lor d (d >>> (8*c.width))) c.low

def cellAt (lut i : Nat) : Nat := (lut >>> (6*i)) &&& 63

def witnessBetween (c : Layout) (a b : Mark) : Option Witness :=
  stT (Nat.land a.rows b.rows) fun r =>
  if r == 0 then none else
    stT (Nat.land a.cols b.cols) fun col =>
    if col == 0 then none else
      stT (r.log2 / c.width) fun i =>
      stT col.log2 fun j =>
      stT (c.col <<< j) fun lone =>
      let cm := c.low
      let fromP := fun m => cellAt c.colLut (((m >>> (i*c.width)) &&& cm).log2)
      let fromN := fun m => cellAt c.rowLut (((m &&& lone).log2) / c.width)
      some ⟨a.tt,b.tt,cellAt c.rowLut i,cellAt c.colLut j,fromP a.mask,fromN a.mask,fromP b.mask,fromN b.mask⟩

def clashes (c : Layout) (a : Mark) : List Mark → Option Witness
  | [] => none
  | b::rest => match witnessBetween c a b with
    | some v => some v
    | none => clashes c a rest

def scan (c : Layout) (once : Nat) : List W → List Mark → Option Witness
  | [], _ => none
  | w::ws, seen =>
    stT (Nat.land w.s0 once) fun v =>
    if v == 0 then scan c once ws seen else
      let low := c.high-c.col
      stT (Nat.land c.high (Nat.lor v (Nat.add (Nat.land v low) low))) fun rows =>
      stT (rowCol c v) fun cs =>
      let a : Mark := ⟨w.tt,v,rows,cs⟩
      match clashes c a seen with
      | some hit => some hit
      | none => scan c once ws (a::seen)

def singles (ws : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun a both => Nat.xor a both)
    (fun w _ k a both => stT (Nat.lor a w.s0) fun u => stT (Nat.lor both (Nat.land a w.s0)) fun d => k u d) ws

def hint (m : Nat) (ws : List W) : Option Witness :=
  let c := atlas m
  if c.width == 0 then none else stT (singles ws 0 0) fun one => scan c one ws []

def block (m t k : Nat) (ws : List W) : Bool :=
  Nat.ble 5 k && Nat.beq (lenW ws) (Nat.succ k) &&
    (match hint m ws with | none => false | some v => validate t ws v)



structure Fall where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def falls (m t : Nat) (ws : List W) (v : Fall) : Bool :=
  (m.testBit v.a && m.testBit v.b && m.testBit v.c && m.testBit v.d) &&
  (t.testBit v.a && !t.testBit v.b && t.testBit v.c && !t.testBit v.d) &&
  ws.all (fun w => !(w.tt.testBit v.a && !w.tt.testBit v.b) &&
    !(w.tt.testBit v.b && !w.tt.testBit v.c) && !(w.tt.testBit v.c && !w.tt.testBit v.d))
def backwards (ws : List W) : Nat :=
  ws.foldr (fun w n => (w.hi &&& w.s1) ||| n) 0
def inspect (m t pairs : Nat) (ws : List W) : Bool :=
  st (pairs ^^^ ncuts false ws) fun f =>
  if f == 0 then false else
  let c := atlas m
  let rows := (c.high &&& (f ||| ((f &&& (c.high-c.col)) + (c.high-c.col)))) >>> (c.width-1)
  let cols := rowCol c f
  st ((pairs ^^^ backwards ws) &&& (rows*c.low) &&& (cols*c.col)) fun middle =>
  if middle == 0 then false else
  let i := middle.log2 / c.width
  let j := middle.log2 % c.width
  falls m t ws ⟨cellAt c.rowLut ((f &&& (c.col <<< j)).log2 / c.width),
    cellAt c.colLut j,cellAt c.rowLut i,cellAt c.colLut (((f >>> (i*c.width)) &&& c.low).log2)⟩
def boundary (m t nu k pairs : Nat) (ws : List W) : Bool :=
  nu == 1 && 6 ≤ k && (m == 0x3cf3cf3c || m == 7722845 || m == 14114165) && inspect m t pairs ws
end ReadOnce605
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              if (ReadOnce605.block cell target (k2 + 3) ws || ReadOnce605.boundary cell target nu (k2 + 3) m60 ws) then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

theorem quad_step (cell target ngoal m60 guard k nu ls pz : Nat) (ws : List W) :
  noptF cell target ngoal m60 guard (k + 3) nu ls pz ws =
    (if (ReadOnce605.block cell target (k + 3) ws || ReadOnce605.boundary cell target nu (k + 3) m60 ws) then false else
      Bool.rec (motive := fun _ => Bool)
        (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) ls pz ws)
        (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) ls pz ws)
        (Nat.beq nu 0)) := rfl

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [quad_step]
  by_cases hcut : (ReadOnce605.block cell target (k + 3) s.ws || ReadOnce605.boundary cell target nu (k + 3) m60 s.ws) = true
  · simp [hcut]
  rw [if_neg hcut]
  cases hnu : Nat.beq nu 0
  · simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩

namespace Chain
def ordered (i j w : Nat) : Prop := ¬ (w.testBit i = true ∧ w.testBit j = false)
private theorem ordered_gate {M i j a b z : Nat} (ha : ordered i j a) (hb : ordered i j b)
    (hz : z ∈ bopM M a b) : ordered i j z := by
  intro h
  exact (bopM_mon M i j a b z hz h).elim ha hb
private theorem extend {P : Nat → Prop} {av : Finset Nat} {z : Nat}
    (ha : ∀ w ∈ av, P w) (hz : P z) : ∀ w ∈ insert z av, P w := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hz
  · exact ha w hw
private theorem no_not {M target i j : Nat} (fall : ¬ ordered i j target)
    (k : Nat) (av : Finset Nat) (bank : ∀ w ∈ av, ordered i j w) :
    ¬ build (bopM M) (uopM M) target k 0 av := by
  induction k generalizing av with
  | zero => intro h; exact fall (bank _ h)
  | succ k ih =>
    intro h
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,_⟩
    · exact ih _ bank skip
    · exact ih _ (extend bank (ordered_gate (bank _ ha) (bank _ hb) hz)) tail
    · omega
private theorem flipped {M i j r s a z : Nat}
    (mi : M.testBit i = true) (mj : M.testBit j = true)
    (mr : M.testBit r = true) (ms : M.testBit s = true)
    (h₁ : ordered i j a) (h₂ : ordered j r a) (h₃ : ordered r s a)
    (hz : z ∈ uopM M a) : ordered i j z ∨ ordered r s z := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  unfold ordered at *
  simp only [Nat.testBit_xor, mi, mj, mr, ms]
  cases e₁ : a.testBit i <;> cases e₂ : a.testBit j <;> cases e₃ : a.testBit r <;> cases e₄ : a.testBit s <;> simp_all
theorem two_falls_exclude_one_not {M target i j r s : Nat}
    (mi : M.testBit i = true) (mj : M.testBit j = true)
    (mr : M.testBit r = true) (ms : M.testBit s = true)
    (fa : ¬ ordered i j target) (fb : ¬ ordered r s target)
    (k : Nat) (av : Finset Nat)
    (bank : ∀ w ∈ av, ordered i j w ∧ ordered j r w ∧ ordered r s w) :
    ¬ build (bopM M) (uopM M) target k 1 av := by
  induction k generalizing av with
  | zero => intro h; exact fa (bank _ h).1
  | succ k ih =>
    intro h
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,a,ha,z,hz,tail⟩
    · exact ih _ bank skip
    · obtain ⟨a1,a2,a3⟩ := bank _ ha
      obtain ⟨b1,b2,b3⟩ := bank _ hb
      exact ih _ (extend bank ⟨ordered_gate a1 b1 hz,ordered_gate a2 b2 hz,ordered_gate a3 b3 hz⟩) tail
    · have hzero : nu = 0 := by omega
      subst nu
      obtain ⟨h₁,h₂,h₃⟩ := bank _ ha
      rcases flipped mi mj mr ms h₁ h₂ h₃ hz with h | h
      · exact no_not fa _ _ (extend (fun w hw => (bank w hw).1) h) tail
      · exact no_not fb _ _ (extend (fun w hw => (bank w hw).2.2) h) tail

end Chain
namespace ReadOnce605
abbrev Pos (t : Nat) := {p : Nat // t.testBit p = true}
abbrev Neg (t : Nat) := {n : Nat // t.testBit n = false}
structure Coloring (t : Nat) (s : Finset Nat) where
  f : Pos t → Neg t → Nat
  inside : ∀ p n, f p n ∈ s
  pos : ∀ p n, (f p n).testBit p.val = true
  neg : ∀ p n, (f p n).testBit n.val = false
  rect : ∀ p n q m, f p n = f q m → f p m = f p n

theorem splitColor {s : Finset Nat} {t a b z : Nat} {rest : Finset Nat}
    (hs : s = insert a (insert b rest)) (ha : a ∉ rest) (hb : b ∉ rest)
    (c : Coloring t (insert z rest))
    (κ : Pos t → Neg t → Nat) (choice : ∀ p n, κ p n = a ∨ κ p n = b)
    (rectangle : ∀ p n q m, κ p n = κ q m → κ p m = κ p n)
    (bits : ∀ p n, c.f p n = z → (κ p n).testBit p.val = true ∧ (κ p n).testBit n.val = false) :
    Nonempty (Coloring t s) := by
  let g (p : Pos t) (n : Neg t) := if c.f p n = z then κ p n else c.f p n
  have hg (p : Pos t) (n : Neg t) (hz : c.f p n ≠ z) : c.f p n ∈ rest :=
    (Finset.mem_insert.mp (c.inside p n)).resolve_left hz
  have hnot (p : Pos t) (n : Neg t) : κ p n ∉ rest := by
    rcases choice p n with h | h <;> simpa only [h] using (by first | exact ha | exact hb)
  refine ⟨⟨g, ?_, ?_, ?_, ?_⟩⟩
  · intro p n; rw [hs]; dsimp [g]; split_ifs with h
    · rcases choice p n with v | v <;> simp [v]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hg p n h))
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).1
    · exact c.pos p n
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).2
    · exact c.neg p n
  · intro p n q m eq
    by_cases u : c.f p n = z <;> by_cases v : c.f q m = z
    · have same := c.rect p n q m (u.trans v.symm)
      simpa only [g, u, same, ite_true] using rectangle p n q m (by simpa only [g,u,v,ite_true] using eq)
    · have h : κ p n = c.f q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot p n (h ▸ hg q m v))
    · have h : c.f p n = κ q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot q m (h ▸ hg p n u))
    · have h : c.f p n = c.f q m := by simpa only [g,u,v,ite_false] using eq
      have cross := c.rect p n q m h
      simp only [g, cross, u, ite_false]

theorem tightColor {M t nu : Nat} {zs : List Nat} {s : Finset Nat}
    (h : liveTrace (bopM M) (uopM M) t nu zs s) (hc : s.card = zs.length+1) :
    Nonempty (Coloring t s) := by
  induction zs generalizing nu s with
  | nil =>
    change s = {t} at h
    exact ⟨⟨fun _ _ => t, fun _ _ => by simp [h], fun p _ => p.property, fun _ n => n.property, fun _ _ _ _ _ => rfl⟩⟩
  | cons z zs ih =>
    rcases h with ⟨_, isU, ⟨A, rest, hok, hout, hs, rfl⟩, tail⟩
    have hz : z ∉ rest := fun h => hout (hs ▸ Finset.mem_union_right _ h)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a,b,hab,rfl,op⟩
      have ht := liveTrace_card tail; rw [Finset.card_insert_of_notMem hz] at ht
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      have hup := Finset.card_insert_le a ({b} : Finset Nat)
      simp only [Finset.card_singleton] at hup
      have hc' : (insert z rest).card = zs.length+1 := by
        rw [Finset.card_insert_of_notMem hz]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
      have hsize : s.card = rest.card+2 := by rw [Finset.card_insert_of_notMem hz] at hc'; simp only [List.length_cons] at hc; omega
      have ha : a ∉ rest := by
        intro hh; have h : a ∈ insert b rest := Finset.mem_insert_of_mem hh
        rw [hs',Finset.insert_eq_of_mem h] at hsize
        have := Finset.card_insert_le b rest; omega
      have hb : b ∉ rest := by
        intro hh; rw [hs',Finset.insert_eq_of_mem hh] at hsize
        have := Finset.card_insert_le a rest; omega
      obtain ⟨c⟩ := ih tail hc'
      have hop := (Finset.mem_filter.mp op).1
      rcases Finset.mem_insert.mp hop with e | e
      · subst z
        apply splitColor hs' ha hb c (fun _ n => if a.testBit n.val then b else a)
        · intro p n; cases a.testBit n.val <;> simp
        · intro p n q m e; exact e.symm
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_and] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
      · have ee := Finset.mem_singleton.mp e; subst z
        apply splitColor hs' ha hb c (fun p _ => if a.testBit p.val then a else b)
        · intro p n; cases a.testBit p.val <;> simp
        · intro p n q m e; rfl
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_or] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a,rfl,_⟩
      rcases tail with ⟨_,_,tail'⟩
      have ht := liveTrace_card tail'; rw [Finset.card_insert_of_notMem hz] at ht
      rw [hs] at hc; simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
theorem noWitness {t : Nat} {ws : List W} {v : Witness} (h : validate t ws v = true)
    (c : Coloring t (ws.map W.tt).toFinset) : False := by
  simp only [validate, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab,hp⟩,hn⟩,hm1⟩,hq1⟩,hm2⟩,hq2⟩,u1⟩,u2⟩,v1⟩,v2⟩ := h
  have owner {a : Nat} (p : Pos t) (n : Neg t) (one : onlyWire ws a p.val n.val = true) : c.f p n = a := by
    obtain ⟨w,hw,hh⟩ := List.mem_map.mp (List.mem_toFinset.mp (c.inside p n))
    have hv := List.all_eq_true.mp one w hw
    rw [hh] at hv
    simpa only [c.pos, c.neg, Bool.not_false, Bool.true_and, Bool.not_true, Bool.or_false, Nat.beq_eq] using hv
  let p : Pos t := ⟨v.p,hp⟩
  let n : Neg t := ⟨v.n,hn⟩
  let m1 : Neg t := ⟨v.m1,hm1⟩
  let q1 : Pos t := ⟨v.q1,hq1⟩
  let m2 : Neg t := ⟨v.m2,hm2⟩
  let q2 : Pos t := ⟨v.q2,hq2⟩
  have A := (c.rect p m1 q1 n ((owner p m1 u1).trans (owner q1 n u2).symm)).trans (owner p m1 u1)
  have B := (c.rect p m2 q2 n ((owner p m2 v1).trans (owner q2 n v2).symm)).trans (owner p m2 v1)
  have ne : v.a ≠ v.b := by intro e; simp [e] at hab
  exact ne (A.symm.trans B)


theorem block_sound {M t k nu ls : Nat} {ws : List W} {zs : List Nat}
    (hn : (ws.map W.tt).Nodup) (hl : zs.length ≤ k)
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ block M t k ws = true := by
  intro h
  simp only [block,Bool.and_eq_true] at h
  obtain ⟨⟨_,hsize⟩,hbad⟩ := h
  have hcard : (ws.map W.tt).toFinset.card = k+1 := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
    simpa only [lenW_eq,Nat.beq_eq] using hsize
  have trace := livePor_to_trace tr
  have hc := liveTrace_card trace
  have hlen : (ws.map W.tt).toFinset.card = zs.length+1 := by omega
  obtain ⟨c⟩ := tightColor trace hlen
  cases e : hint M ws with
  | none => simp [e] at hbad
  | some v => exact noWitness (by simpa [e] using hbad) c


theorem falls_sound {M t : Nat} {ws : List W} {ls : Nat} {zs : List Nat} {v : Fall}
    (h : falls M t ws v = true)
    (tr : livePor (bopM M) (uopM M) t 1 ls zs (ws.map W.tt).toFinset) : False := by
  simp only [falls,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ma,mb⟩,mc⟩,md⟩,⟨⟨⟨ta,tb⟩,tc⟩,td⟩⟩,hw⟩ := h
  apply Chain.two_falls_exclude_one_not ma mb mc md (fun h => h ⟨ta,tb⟩) (fun h => h ⟨tc,td⟩)
    zs.length (ws.map W.tt).toFinset _ (liveTrace_to_build (livePor_to_trace tr))
  intro w mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  have hh := hw a ha
  unfold Chain.ordered
  rcases hh with ⟨⟨h1,h2⟩,h3⟩
  constructor
  · rintro ⟨x,y⟩; simp [x,y] at h1
  constructor
  · rintro ⟨x,y⟩; simp [x,y] at h2
  · rintro ⟨x,y⟩; simp [x,y] at h3
theorem boundary_sound {M t nu k pairs ls : Nat} {ws : List W} {zs : List Nat}
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ boundary M t nu k pairs ws = true := by
  intro h
  simp only [boundary,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hn,_⟩,_⟩,bad⟩ := h
  subst nu
  simp only [inspect,st_eq] at bad
  split at bad
  · contradiction
  split at bad
  · contradiction
  · exact falls_sound bad tr
end ReadOnce605

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        rw [quad_step]
        have both : (ReadOnce605.block M target (k+3) ws || ReadOnce605.boundary M target nu (k+3) (2^pairs.length-1) ws) ≠ true := by
          intro h; simp only [Bool.or_eq_true] at h; exact h.elim (ReadOnce605.block_sound hnd hle hpor) (ReadOnce605.boundary_sound hpor)
        rw [if_neg both]
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 0xfffffffff
def TARGET_FULL : ℕ := 0x448615b29

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,0x3f000000,0xfc0000000,0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)

lemma subRefute_cap_k {M k nu : ℕ} (h : SubRefute M k k) : SubRefute M k nu :=
  fun hb => h (build_cap_k hb)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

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

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (0x448615b29 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

namespace Sym
def idx (i j r : Nat) := if r = i then j else if r = j then i else r
def sw (i j a : Nat) := if a.testBit i = a.testBit j then a else a ^^^ ((2^i) ||| (2^j))
set_option maxHeartbeats 1000000 in
theorem bit_sw (i j a r : Nat) : (sw i j a).testBit r = a.testBit (idx i j r) := by
  by_cases h : i = j
  · subst j
    simp [sw,idx]; split <;> simp_all
  by_cases hi : r = i
  · subst r
    simp only [sw,idx,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  by_cases hj : r = j
  · subst r
    simp only [sw,idx,if_neg hi,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  simp [sw,idx,hi,hj]
  split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,Ne.symm]
def applySw : List (Nat × Nat) → Nat → Nat
  | [],a => a
  | (i,j)::ps,a => applySw ps (sw i j a)
def loc : List (Nat × Nat) → Nat → Nat
  | [],r => r
  | (i,j)::ps,r => idx i j (loc ps r)
set_option maxHeartbeats 1000000 in
theorem bit_apply (ps : List (Nat × Nat)) (a r : Nat) :
    (applySw ps a).testBit r = a.testBit (loc ps r) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [applySw,loc,ih,bit_sw]
set_option maxHeartbeats 1000000 in
theorem sw_inj (i j : Nat) : Function.Injective (sw i j) := by
  intro a b eq
  apply Nat.eq_of_testBit_eq
  intro r
  have ht := congrArg (fun z : Nat => z.testBit (idx i j r)) eq
  simp only [bit_sw] at ht
  by_cases hi : r = i <;> by_cases hj : r = j <;> simp_all [idx]
set_option maxHeartbeats 1000000 in
theorem inj (ps : List (Nat × Nat)) : Function.Injective (applySw ps) := by
  induction ps with
  | nil => exact fun _ _ h => h
  | cons p _ ih => exact (ih.comp (sw_inj p.1 p.2))
set_option maxHeartbeats 1000000 in
theorem zero (ps) : applySw ps 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply]
set_option maxHeartbeats 1000000 in
theorem andW (ps) (a b : Nat) : applySw ps (a &&& b) = applySw ps a &&& applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_land]
set_option maxHeartbeats 1000000 in
theorem orW (ps) (a b : Nat) : applySw ps (a ||| b) = applySw ps a ||| applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_lor]
set_option maxHeartbeats 1000000 in
theorem xorW (ps) (a b : Nat) : applySw ps (a ^^^ b) = applySw ps a ^^^ applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_xor]
set_option maxHeartbeats 1000000 in
theorem bmap (ps) {M a b z : Nat} (hz : z ∈ bopM M a b) :
    applySw ps z ∈ bopM (applySw ps M) (applySw ps a) (applySw ps b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1.elim (fun e => Or.inl (e ▸ andW ps a b)) (fun e => Or.inr (e ▸ orW ps a b)),
    fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem umap (ps) {M a z : Nat} (hz : z ∈ uopM M a) :
    applySw ps z ∈ uopM (applySw ps M) (applySw ps a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1 ▸ xorW ps M a, fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem mapBuild (ps) {M t k nu : Nat} {av : Finset Nat}
    (hb : build (bopM M) (uopM M) t k nu av) :
    build (bopM (applySw ps M)) (uopM (applySw ps M)) (applySw ps t) k nu (av.image (applySw ps)) := by
  induction k generalizing nu av with
  | zero => exact Finset.mem_image_of_mem _ hb
  | succ k ih =>
    rcases hb with h | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨n,hn,a,ha,z,hz,tail⟩
    · exact Or.inl (ih h)
    · exact Or.inr (Or.inl ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
        fun e => hab (inj ps e),_,bmap ps hz,by simpa only [Finset.image_insert] using ih tail⟩)
    · exact Or.inr (Or.inr ⟨_,hn,_,Finset.mem_image_of_mem _ ha,_,umap ps hz,
        by simpa only [Finset.image_insert] using ih tail⟩)
set_option maxHeartbeats 1000000 in
theorem transfer (ps : List (Nat × Nat)) {A B k nu : Nat}
    (hm : applySw ps A = B) (ht : applySw ps (TARGET_FULL &&& A) = TARGET_FULL &&& B)
    (hav : (avM A).image (applySw ps) ⊆ avM B) (hb : SubRefute B k nu) : SubRefute A k nu := by
  intro h
  have hh := mapBuild ps h
  rw [hm,ht] at hh
  exact hb (build_subset hh hav)
theorem reuse (ps : List (Nat × Nat)) {A B k nu : Nat}
    (checks : decide (applySw ps A = B) && decide (applySw ps (TARGET_FULL &&& A) = TARGET_FULL &&& B) &&
      decide ((avM A).image (applySw ps) ⊆ avM B) = true)
    (h : SubRefute B k nu) : SubRefute A k nu := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  exact transfer ps checks.1.1 checks.1.2 checks.2 h
end Sym
end CircP
structure Job where
  cell : Nat
  target : Nat
  neg : Nat
  pairs : Nat
  guard : Nat
  init : Nat
  budget : Nat
  lanes : List (Nat × Nat)

def Job.inputs (p : Job) := mkInpw p.cell p.target p.lanes
def Job.roots (p : Job) : List St :=
  (p.inputs.sublists.filter (okRoot p.pairs p.guard p.init p.budget)).map
    (fun l => ⟨0,p.init - sumC l,l⟩)
def Job.valid (p : Job) := checkNode p.cell p.target p.neg p.pairs p.guard p.init p.budget p.lanes p.inputs
def Job.reject (p : Job) (s : St) := !noptF p.cell p.target p.neg p.pairs p.guard p.budget 1 s.ls s.pz s.ws
def Job.clear (p : Job) := p.roots.all p.reject

theorem Job.cert (p : Job) (hv : p.valid = true)
    (sub : ∀ a ∈ p.lanes, SubRefute a.1 (a.2 - 1) 1)
    (hr : p.clear = true) : SubRefute p.cell p.budget 1 :=
  prove_submat hv sub hr

end PEqualNP.Outside.V_meta_124955__k14.Search
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def wire0 : W := ⟨0x3f,0x3fffffffffffff,0x1c00070001c00070001c00070001c00070001c00070001c0007,0x3fff8fffe3fff8,0x1c00070001c00070001c00070001c00070001ffff8fffe3fff8,0x1000000000,0x0,0x1000000000⟩
def wire1 : W := ⟨0xfc0,0xfffffffffffffc0000000000000,0xe00038000e00038000e00038000e00038000e00038000e00038,0xfff1fffc7fff1c0000000000000,0xe00038000e00038000e00038fff1fffc7fff1c0038000e00038,0x40000000,0x0,0x40000000⟩
def wire2 : W := ⟨0x3f000,0x3fffffffffffff000000000000000000000000000,0x70001c00070001c00070001c00070001c00070001c00070001c0,0x3fe3fff8fffe3f000000000000000000000000000,0x70001c000703fe3fff8fffe3f0070001c00070001c00070001c0,0x0,0x0,0x0⟩
def wire3 : W := ⟨0xfc0000,0x3ffffffffc0000000000000000000000000000000000000000,0x78001e00078001e00078001e00078001e00078001e00078001e00,0x3e1fff87fc0000000000000000000000000000000000000000,0x7803e1fff87fc1e00078001e00078001e00078001e00078001e00,0x1,0x0,0x1⟩
def wire5 : W := ⟨0x1041041,0x3ffff00000000000000000000003ffff,0x88202208088202208088202208088202208088202208088202208,0x3ddf700000000000000000000003ddf7,0x8820220808820220808823ddf708820220808820220808823ddf7,0x40000,0x0,0x40000⟩
def wire7 : W := ⟨0x4104104,0xffffc0000000000000ffffc0000000000000,0x220088802220088802220088802220088802220088802220088802,0xddff40000000000000ddff40000000000000,0x220088802220088802ddff48802220088802ddff48802220088802,0x1000,0x0,0x1000⟩
def wire8 : W := ⟨0x8208208,0xffffc0000ffffc000000000000000003ffff000000000ffffc0000,0x2000080002000080002000080002000080002000080002000080,0xffdfc0000ffdfc000000000000000003ff7f000000000ffdfc0000,0xffdfc0080ffdfc008000200008000203ff7f002000080ffdfc0080,0x1000000,0x0,0x1000000⟩
def wire9 : W := ⟨0x10410410,0x3ffff00003ffff000000000000000000000000000000000000,0x400910024400910024400910024400910024400910024400910024,0x2ffdb00002ffdb000000000000000000000000000000000000,0x40092ffdb40092ffdb400910024400910024400910024400910024,0x1,0x0,0x1⟩
def wire10 : W := ⟨0x20820820,0xffffc000000003ffff000000000,0x844021100844021100844021100844021100844021100844021100,0x7bbfc000000001eeff000000000,0x8440211008440211008440211007bbfe110084401eeff844021100,0x40,0x0,0x40⟩
def root : St := ⟨0,0x21861820820,[wire0,wire1,wire2,wire3,wire5,wire7,wire8,wire9,wire10]⟩
def binary := kidsLB 0x3fffffff 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 11 root
def unary := kidsLU 0x3fffffff 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 11 root
theorem split
    (hb : binary.all (fun s => !noptF 0x3fffffff 0x8615b29 0x379ea4d6 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 11 1 s.ls s.pz s.ws) = true)
    (hu : unary.all (fun s => !noptF 0x3fffffff 0x8615b29 0x379ea4d6 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 11 0 s.ls s.pz s.ws) = true) :
    !noptF 0x3fffffff 0x8615b29 0x379ea4d6 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 12 1 root.ls root.pz root.ws = true := by
  have e := expand_refute 0x3fffffff 0x8615b29 0x379ea4d6 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 9 1 [root] (by decide +kernel) (by simpa [binary] using hb) (by simpa [unary] using hu)
  simpa using e
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def v0 : W := ⟨0xfff,0xfffffffffffffffffffffffffff,0xfc003f000fc003f000fc003f000fc003f000fc003f000fc003f,0xfff03ffc0fff03ffc0fff03ffc0,0xfc003f000fc003f000fc003ffff03ffc0fff03ffc0fff03ffc0,0x0,0x0,0x0⟩
def v1 : W := ⟨0x3f,0x3fffffffffffff,0x1c00070001c00070001c00070001c00070001c00070001c0007,0x3fff8fffe3fff8,0x1c00070001c00070001c00070001c00070001ffff8fffe3fff8,0x1000000000,0x0,0x1000000000⟩
def v2 : W := ⟨0x3f000,0x3fffffffffffff000000000000000000000000000,0x70001c00070001c00070001c00070001c00070001c00070001c0,0x3fe3fff8fffe3f000000000000000000000000000,0x70001c000703fe3fff8fffe3f0070001c00070001c00070001c0,0x0,0x0,0x0⟩
def v3 : W := ⟨0xfc0000,0x3ffffffffc0000000000000000000000000000000000000000,0x78001e00078001e00078001e00078001e00078001e00078001e00,0x3e1fff87fc0000000000000000000000000000000000000000,0x7803e1fff87fc1e00078001e00078001e00078001e00078001e00,0x1,0x0,0x1⟩
def v4 : W := ⟨0x1041041,0x3ffff00000000000000000000003ffff,0x88202208088202208088202208088202208088202208088202208,0x3ddf700000000000000000000003ddf7,0x8820220808820220808823ddf708820220808820220808823ddf7,0x40000,0x0,0x40000⟩
def v5 : W := ⟨0x4104104,0xffffc0000000000000ffffc0000000000000,0x220088802220088802220088802220088802220088802220088802,0xddff40000000000000ddff40000000000000,0x220088802220088802ddff48802220088802ddff48802220088802,0x1000,0x0,0x1000⟩
def v6 : W := ⟨0x8208208,0xffffc0000ffffc000000000000000003ffff000000000ffffc0000,0x2000080002000080002000080002000080002000080002000080,0xffdfc0000ffdfc000000000000000003ff7f000000000ffdfc0000,0xffdfc0080ffdfc008000200008000203ff7f002000080ffdfc0080,0x1000000,0x0,0x1000000⟩
def v7 : W := ⟨0x10410410,0x3ffff00003ffff000000000000000000000000000000000000,0x400910024400910024400910024400910024400910024400910024,0x2ffdb00002ffdb000000000000000000000000000000000000,0x40092ffdb40092ffdb400910024400910024400910024400910024,0x1,0x0,0x1⟩
def v8 : W := ⟨0x20820820,0xffffc000000003ffff000000000,0x844021100844021100844021100844021100844021100844021100,0x7bbfc000000001eeff000000000,0x8440211008440211008440211007bbfe110084401eeff844021100,0x40,0x0,0x40⟩
def v9 : W := ⟨0xfc0,0xfffffffffffffc0000000000000,0xe00038000e00038000e00038000e00038000e00038000e00038,0xfff1fffc7fff1c0000000000000,0xe00038000e00038000e00038fff1fffc7fff1c0038000e00038,0x40000000,0x0,0x40000000⟩
def v10 : W := ⟨0x3f03f,0x3fffffffffffff00000000000003fffffffffffff,0x71c01c70071c01c70071c01c70071c01c70071c01c70071c01c7,0x3fe38ff8e3fe3800000000000003fe38ff8e3fe38,0x71c01c70071ffe38ff8e3fe380071c01c70071ffe38ff8e3fe38,0x0,0x0,0x0⟩
def v11 : W := ⟨0xfc003f,0x3ffffffffc000000000000000000000000003fffffffffffff,0x781c1e070781c1e070781c1e070781c1e070781c1e070781c1e07,0x3e1f8f87e0000000000000000000000000003e1f8f87e3e1f8,0x781fe1f8f87e01e070781c1e070781c1e070781fe1f8f87e3e1f8,0x0,0x0,0x0⟩
def v12 : W := ⟨0x410413f,0xffffc0000000000000ffffffffffffffffff,0x2201c88072201c88072201c88072201c88072201c88072201c8807,0xddfe00000000000000ddfe377f8ddfe377f8,0x2201c88072201c8807ddfe088072201c8807ddfe377f8ddfe377f8,0x0,0x0,0x0⟩
def v13 : W := ⟨0x820823f,0xffffc0000ffffc000000000000000003ffff00003fffffffffffff,0x21c00870021c00870021c00870021c00870021c00870021c0087,0xffde00000ffde0000000000000000003ff7800003ff78ffde3ff78,0xffde00087ffde000870021c00870021fff780021fff78ffde3ff78,0x0,0x0,0x0⟩
def v14 : W := ⟨0x1041043f,0x3ffff00003ffff00000000000000000000003fffffffffffff,0x4009d00274009d00274009d00274009d00274009d00274009d0027,0x2ffd800002ffd800000000000000000000002ffd8bff62ffd8,0x4009effd84009effd84009d00274009d00274009effd8bff62ffd8,0x0,0x0,0x0⟩
def v15 : W := ⟨0x3ffc0,0x3ffffffffffffffffffffffffffc0000000000000,0x7e001f8007e001f8007e001f8007e001f8007e001f8007e001f8,0x3fe07ff81ffe07ff81ffe07ff81c0000000000000,0x7e001f8007e3fe07ff81ffe07ff81ffe07ff81c01f8007e001f8,0x0,0x0,0x0⟩
def v16 : W := ⟨0xfc0fc0,0x3ffffffffc0000000000000fffffffffffffc0000000000000,0x78e01e38078e01e38078e01e38078e01e38078e01e38078e01e38,0x3e1c7f871c0000000000000f871fe1c7f871c0000000000000,0x78e3e1c7f871c1e38078e01e38f871fe1c7f871c1e38078e01e38,0x0,0x0,0x0⟩
def v17 : W := ⟨0x1041fc1,0x3fffffffffffffffffc000000003ffff,0x88e02238088e02238088e02238088e02238088e02238088e02238,0x3ddc7f771fddc7f771c000000003ddc7,0x88e02238088e02238088e3ddc7f771fddc7f771c2238088e3ddc7,0x0,0x0,0x0⟩
def v18 : W := ⟨0x8208fc8,0xffffc0000ffffc0000000000000fffffffffffffc0000ffffc0000,0x2e000b8002e000b8002e000b8002e000b8002e000b8002e000b8,0xffd1c0000ffd1c0000000000000ffd1fff47ffd1c0000ffd1c0000,0xffd1c00b8ffd1c00b8002e000b8ffd1fff47ffd1c00b8ffd1c00b8,0x0,0x0,0x0⟩
def v19 : W := ⟨0x10410fd0,0x3ffff00003ffff000000000fffffffffffffc0000000000000,0x400f1003c400f1003c400f1003c400f1003c400f1003c400f1003c,0x2ffc300002ffc3000000000bff0effc3bff0c0000000000000,0x400f2ffc3400f2ffc3400f1003cbff0effc3bff0d003c400f1003c,0x0,0x0,0x0⟩
def v20 : W := ⟨0xfff000,0x3ffffffffffffffffffffff000000000000000000000000000,0x7f001fc007f001fc007f001fc007f001fc007f001fc007f001fc0,0x3e03ff80ffe03ff80ffe03f000000000000000000000000000,0x7f03e03ff80ffe03ff80ffe03f07f001fc007f001fc007f001fc0,0x0,0x0,0x0⟩
def v21 : W := ⟨0x823f208,0xffffc0000ffffffffffffffffff00003ffff000000000ffffc0000,0x70001c00070001c00070001c00070001c00070001c00070001c0,0xff8fc0000ff8fffe3fff8fffe3f00003fe3f000000000ff8fc0000,0xff8fc01c0ff8fffe3fff8fffe3f00703fe3f0070001c0ff8fc01c0,0x0,0x0,0x0⟩
def v22 : W := ⟨0x2083f820,0x3fffffffffffffffffc000000003ffff000000000,0x8470211c08470211c08470211c08470211c08470211c08470211c0,0x1ee3f7b8fdee3f7b8fc000000001ee3f000000000,0x8470211c084701ee3f7b8fdee3f7b8fe11c084701ee3f8470211c0,0x0,0x0,0x0⟩
def v23 : W := ⟨0x1fc1041,0x3ffffffffc000000003ffff00000000000000000000003ffff,0xf8203e080f8203e080f8203e080f8203e080f8203e080f8203e08,0x3c1f7f07dc000000003c1f700000000000000000000003c1f7,0xf823c1f7f07dc3e080f823c1f70f8203e080f8203e080f823c1f7,0x0,0x0,0x0⟩
def v24 : W := ⟨0x4fc4104,0x3ffffffffc0000ffffc0000000000000ffffc0000000000000,0x278089e02278089e02278089e02278089e02278089e02278089e02,0x361fdd87f40000d87f40000000000000d87f40000000000000,0x2780b61fdd87f49e02d87f49e02278089e02d87f49e02278089e02,0x0,0x0,0x0⟩
def v25 : W := ⟨0x8fc8208,0xfffffffffffffc000000000000000003ffff000000000ffffc0000,0x7a001e8007a001e8007a001e8007a001e8007a001e8007a001e80,0xf85ffe17ff85fc000000000000000003e17f000000000f85fc0000,0xf85ffe17ff85fc1e8007a001e8007a03e17f07a001e80f85fc1e80,0x0,0x0,0x0⟩
def v26 : W := ⟨0x20fe0820,0x3ffffffffc0000000000000ffffc000000003ffff000000000,0x87c021f0087c021f0087c021f0087c021f0087c021f0087c021f00,0x1e0ff783fc0000000000000783fc000000001e0ff000000000,0x87c01e0ff783fe1f0087c021f00783fe1f0087c01e0ff87c021f00,0x0,0x0,0x0⟩
def v27 : W := ⟨0x9249249,0xffffc0000ffffc000000003ffff00003ffff000000000fffffffff,0x8a20228808a20228808a20228808a20228808a20228808a202288,0xf75dc0000f75dc000000003dd7700003dd77000000000f75dfdd77,0xf75dc2288f75dc228808a23dd7708a23dd7708a202288f75dfdd77,0x0,0x0,0x0⟩
def v28 : W := ⟨0xc30c30c,0xffffc0000ffffc0000ffffc000000003ffffffffc0000ffffc0000,0x222088882222088882222088882222088882222088882222088882,0xdddf40000dddf40000dddf4000000003777ddddf40000dddf40000,0xdddf48882dddf48882dddf488822220b777ddddf48882dddf48882,0x0,0x0,0x0⟩
def v29 : W := ⟨0x18618618,0xffffffffffffffffff00000000000003ffff000000000ffffc0000,0x4029100a44029100a44029100a44029100a44029100a44029100a4,0xbfd6eff5bbfd6eff5b00000000000002ff5b000000000bfd6c0000,0xbfd6eff5bbfd6eff5b4029100a440292ff5b4029100a4bfd6d00a4,0x0,0x0,0x0⟩
def v30 : W := ⟨0x28a28a28,0xffffc0000ffffc0000000000000fffffffff00003ffffffffc0000,0x846021180846021180846021180846021180846021180846021180,0x7b9fc00007b9fc00000000000007b9fdee7f00001ee7f7b9fc0000,0x7b9fe11807b9fe11808460211807b9fdee7f84601ee7f7b9fe1180,0x0,0x0,0x0⟩
def v31 : W := ⟨0x3fffffc0,0xffffffffffffffffffffffffffffffffffffffffc0000000000000,0xfffe3fff8fffe3fff8fffe3fff8fffe3fff8fffe3fff8fffe3fff8,0x1c00070001c00070001c00070001c00070001c0000000000000,0x1c00070001c00070001c00070001c00070001ffff8fffe3fff8,0x0,0x1000000000,0x1000000000⟩
def v32 : W := ⟨0x3ffff03f,0xfffffffffffffffffffffffffff00000000000003fffffffffffff,0xfff1fffc7fff1fffc7fff1fffc7fff1fffc7fff1fffc7fff1fffc7,0xe00038000e00038000e00038000000000000000038000e00038,0xe00038000e00038000e00038fff1fffc7fff1c0038000e00038,0x0,0x40000000,0x40000000⟩
def v33 : W := ⟨0x3ffc0fff,0xfffffffffffffc0000000000000fffffffffffffffffffffffffff,0xff8fffe3fff8fffe3fff8fffe3fff8fffe3fff8fffe3fff8fffe3f,0x70001c00070000000000000000070001c00070001c00070001c0,0x70001c000703fe3fff8fffe3f0070001c00070001c00070001c0,0x0,0x0,0x0⟩
def v34 : W := ⟨0x37df7df7,0x3ffff00003fffffffffffffffffc0000fffffffff00003ffff,0xffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7f,0x80000000080002000080002000000002000080000000080,0xffdfc0080ffdfc008000200008000203ff7f002000080ffdfc0080,0x0,0x1000000,0x1000000⟩
def s0 : St := ⟨0xfff,0x20861820820,[v0,v1,v2,v3,v4,v5,v6,v7,v8]⟩
def s1 : St := ⟨0xfff,0x21821820820,[v0,v9,v2,v3,v4,v5,v6,v7,v8]⟩
def s2 : St := ⟨0xfff,0x20821820820,[v0,v1,v9,v2,v3,v4,v5,v6,v7,v8]⟩
def s3 : St := ⟨0x3f03f,0x20861820820,[v10,v1,v9,v3,v4,v5,v6,v7,v8]⟩
def s4 : St := ⟨0x3f03f,0x21861820820,[v10,v2,v9,v3,v4,v5,v6,v7,v8]⟩
def s5 : St := ⟨0x3f03f,0x20861820820,[v10,v1,v2,v9,v3,v4,v5,v6,v7,v8]⟩
def s6 : St := ⟨0xfc003f,0x20861820820,[v11,v1,v9,v2,v4,v5,v6,v7,v8]⟩
def s7 : St := ⟨0x410413f,0x21861820820,[v12,v9,v2,v3,v4,v6,v7,v8]⟩
def s8 : St := ⟨0x410413f,0x20861820820,[v12,v1,v9,v2,v3,v4,v6,v7,v8]⟩
def s9 : St := ⟨0x820823f,0x21860820820,[v13,v6,v9,v2,v3,v4,v5,v7,v8]⟩
def s10 : St := ⟨0x820823f,0x20860820820,[v13,v1,v6,v9,v2,v3,v4,v5,v7,v8]⟩
def s11 : St := ⟨0x1041043f,0x21861820820,[v14,v9,v2,v3,v4,v5,v6,v8]⟩
def s12 : St := ⟨0x1041043f,0x20861820820,[v14,v1,v9,v2,v3,v4,v5,v6,v8]⟩
def s13 : St := ⟨0x3ffc0,0x21821820820,[v15,v9,v1,v3,v4,v5,v6,v7,v8]⟩
def s14 : St := ⟨0x3ffc0,0x21861820820,[v15,v2,v1,v3,v4,v5,v6,v7,v8]⟩
def s15 : St := ⟨0x3ffc0,0x21821820820,[v15,v9,v2,v1,v3,v4,v5,v6,v7,v8]⟩
def s16 : St := ⟨0xfc0fc0,0x21821820820,[v16,v9,v1,v2,v4,v5,v6,v7,v8]⟩
def s17 : St := ⟨0x1041fc1,0x21861820820,[v17,v1,v2,v3,v5,v6,v7,v8]⟩
def s18 : St := ⟨0x1041fc1,0x21821820820,[v17,v9,v1,v2,v3,v5,v6,v7,v8]⟩
def s19 : St := ⟨0x8208fc8,0x21860820820,[v18,v6,v1,v2,v3,v4,v5,v7,v8]⟩
def s20 : St := ⟨0x8208fc8,0x21820820820,[v18,v9,v6,v1,v2,v3,v4,v5,v7,v8]⟩
def s21 : St := ⟨0x10410fd0,0x21861820820,[v19,v1,v2,v3,v4,v5,v6,v8]⟩
def s22 : St := ⟨0x10410fd0,0x21821820820,[v19,v9,v1,v2,v3,v4,v5,v6,v8]⟩
def s23 : St := ⟨0xfff000,0x21861820820,[v20,v2,v1,v9,v4,v5,v6,v7,v8]⟩
def s24 : St := ⟨0x823f208,0x21861820820,[v21,v2,v1,v9,v3,v4,v5,v7,v8]⟩
def s25 : St := ⟨0x823f208,0x21860820820,[v21,v2,v6,v1,v9,v3,v4,v5,v7,v8]⟩
def s26 : St := ⟨0x2083f820,0x21861820820,[v22,v1,v9,v3,v4,v5,v6,v7]⟩
def s27 : St := ⟨0x2083f820,0x21861820820,[v22,v2,v1,v9,v3,v4,v5,v6,v7]⟩
def s28 : St := ⟨0x1fc1041,0x21861820820,[v23,v1,v9,v2,v5,v6,v7,v8]⟩
def s29 : St := ⟨0x4fc4104,0x21861820820,[v24,v1,v9,v2,v4,v6,v7,v8]⟩
def s30 : St := ⟨0x8fc8208,0x21860820820,[v25,v6,v1,v9,v2,v4,v5,v7,v8]⟩
def s31 : St := ⟨0x20fe0820,0x21861820820,[v26,v1,v9,v2,v4,v5,v6,v7]⟩
def s32 : St := ⟨0x9249249,0x21860820820,[v27,v6,v1,v9,v2,v3,v5,v7,v8]⟩
def s33 : St := ⟨0xc30c30c,0x21860820820,[v28,v6,v1,v9,v2,v3,v4,v7,v8]⟩
def s34 : St := ⟨0x18618618,0x21860820820,[v29,v6,v1,v9,v2,v3,v4,v5,v8]⟩
def s35 : St := ⟨0x28a28a28,0x21860820820,[v30,v6,v1,v9,v2,v3,v4,v5,v7]⟩
def s36 : St := ⟨0x3fffffc0,0x20861820820,[v31,v9,v2,v3,v4,v5,v6,v7,v8]⟩
def s37 : St := ⟨0x3ffff03f,0x21821820820,[v32,v1,v2,v3,v4,v5,v6,v7,v8]⟩
def s38 : St := ⟨0x3ffc0fff,0x21861820820,[v33,v1,v9,v3,v4,v5,v6,v7,v8]⟩
def s39 : St := ⟨0x3ffc0fff,0x21861820820,[v33,v2,v1,v9,v3,v4,v5,v6,v7,v8]⟩
def s40 : St := ⟨0x37df7df7,0x21860820820,[v34,v1,v9,v2,v3,v4,v5,v7,v8]⟩
theorem recoverbinary : binary = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35] := by rfl
theorem recoverunary : unary = [s36,s37,s38,s39,s40] := by rfl
def okChild (nu : Nat) (s : St) := !noptF 0x3fffffff 0x8615b29 0x379ea4d6 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 11 nu s.ls s.pz s.ws
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def go (nu : Nat) (x : St) := !noptF 0x3fffffff 0x8615b29 0x379ea4d6 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 10 nu x.ls x.pz x.ws
def bKids (x : St) := kidsLB 0x3fffffff 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 10 x
def uKids (x : St) := kidsLU 0x3fffffff 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 10 x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nextSplit (x : St) (ng : !isGoalW 0x8615b29 x.ws = true)
    (hb : (bKids x).all (go 1) = true) (hu : (uKids x).all (go 0) = true) : okChild 1 x = true := by
  have e := expand_refute 0x3fffffff 0x8615b29 0x379ea4d6 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 8 1 [x] (by simpa using ng) (by simpa [bKids,go] using hb) (by simpa [uKids,go] using hu)
  simpa [okChild] using e
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exhaustiveStart :
    (((mkInpw 0x3fffffff 0x8615b29 [(0x2f02fbef,10),(8255455,11),(0x39e79e79,11),(0x3cf3cf3c,11),(14114165,10),(0x3ffff03f,10),(0x3fffffc0,10)]).sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 0x228a2861862 12)).map
      (fun l => (⟨0,0x228a2861862 - sumC l,l⟩ : St))) = [root] := by rfl
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass0 : okChild 1 s0 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass1 : okChild 1 s1 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass2 : okChild 1 s2 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass3 : okChild 1 s3 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline4 := bKids s4
theorem hb4_0 : sliceOK bline4 (go 1) 0 3 := by decide +kernel
theorem hb4_3 : sliceOK bline4 (go 1) 3 3 := by decide +kernel
theorem hb4_6 : sliceOK bline4 (go 1) 6 3 := by decide +kernel
theorem hb4_9 : sliceOK bline4 (go 1) 9 3 := by decide +kernel
theorem hb4_12 : sliceOK bline4 (go 1) 12 3 := by decide +kernel
theorem hb4_15 : sliceOK bline4 (go 1) 15 3 := by decide +kernel
theorem hb4_18 : sliceOK bline4 (go 1) 18 3 := by decide +kernel
theorem hb4_21 : sliceOK bline4 (go 1) 21 3 := by decide +kernel
theorem hb4_24 : sliceOK bline4 (go 1) 24 3 := by decide +kernel
theorem bAll4 : bline4.all (go 1) = true := by
  change (bline4.drop 0).all (go 1) = true
  apply joinSlice hb4_0
  apply joinSlice hb4_3
  apply joinSlice hb4_6
  apply joinSlice hb4_9
  apply joinSlice hb4_12
  apply joinSlice hb4_15
  apply joinSlice hb4_18
  apply joinSlice hb4_21
  apply joinSlice hb4_24
  exact endSlices (by decide +kernel)
def uline4 := uKids s4
theorem hu4_0 : sliceOK uline4 (go 0) 0 3 := by decide +kernel
theorem hu4_3 : sliceOK uline4 (go 0) 3 3 := by decide +kernel
theorem uAll4 : uline4.all (go 0) = true := by
  change (uline4.drop 0).all (go 0) = true
  apply joinSlice hu4_0
  apply joinSlice hu4_3
  exact endSlices (by decide +kernel)
theorem pass4 : okChild 1 s4 = true := nextSplit _ (by decide +kernel) bAll4 uAll4
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline5 := bKids s5
theorem hb5_0 : sliceOK bline5 (go 1) 0 3 := by decide +kernel
theorem hb5_3 : sliceOK bline5 (go 1) 3 3 := by decide +kernel
theorem hb5_6 : sliceOK bline5 (go 1) 6 3 := by decide +kernel
theorem hb5_9 : sliceOK bline5 (go 1) 9 3 := by decide +kernel
theorem hb5_12 : sliceOK bline5 (go 1) 12 3 := by decide +kernel
theorem hb5_15 : sliceOK bline5 (go 1) 15 3 := by decide +kernel
theorem hb5_18 : sliceOK bline5 (go 1) 18 3 := by decide +kernel
theorem hb5_21 : sliceOK bline5 (go 1) 21 3 := by decide +kernel
theorem hb5_24 : sliceOK bline5 (go 1) 24 3 := by decide +kernel
theorem hb5_27 : sliceOK bline5 (go 1) 27 3 := by decide +kernel
theorem bAll5 : bline5.all (go 1) = true := by
  change (bline5.drop 0).all (go 1) = true
  apply joinSlice hb5_0
  apply joinSlice hb5_3
  apply joinSlice hb5_6
  apply joinSlice hb5_9
  apply joinSlice hb5_12
  apply joinSlice hb5_15
  apply joinSlice hb5_18
  apply joinSlice hb5_21
  apply joinSlice hb5_24
  apply joinSlice hb5_27
  exact endSlices (by decide +kernel)
def uline5 := uKids s5
theorem hu5_0 : sliceOK uline5 (go 0) 0 3 := by decide +kernel
theorem hu5_3 : sliceOK uline5 (go 0) 3 3 := by decide +kernel
theorem uAll5 : uline5.all (go 0) = true := by
  change (uline5.drop 0).all (go 0) = true
  apply joinSlice hu5_0
  apply joinSlice hu5_3
  exact endSlices (by decide +kernel)
theorem pass5 : okChild 1 s5 = true := nextSplit _ (by decide +kernel) bAll5 uAll5
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass6 : okChild 1 s6 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline7 := bKids s7
theorem hb7_0 : sliceOK bline7 (go 1) 0 3 := by decide +kernel
theorem hb7_3 : sliceOK bline7 (go 1) 3 3 := by decide +kernel
theorem hb7_6 : sliceOK bline7 (go 1) 6 3 := by decide +kernel
theorem hb7_9 : sliceOK bline7 (go 1) 9 3 := by decide +kernel
theorem hb7_12 : sliceOK bline7 (go 1) 12 3 := by decide +kernel
theorem hb7_15 : sliceOK bline7 (go 1) 15 3 := by decide +kernel
theorem bAll7 : bline7.all (go 1) = true := by
  change (bline7.drop 0).all (go 1) = true
  apply joinSlice hb7_0
  apply joinSlice hb7_3
  apply joinSlice hb7_6
  apply joinSlice hb7_9
  apply joinSlice hb7_12
  apply joinSlice hb7_15
  exact endSlices (by decide +kernel)
def uline7 := uKids s7
theorem hu7_0 : sliceOK uline7 (go 0) 0 3 := by decide +kernel
theorem hu7_3 : sliceOK uline7 (go 0) 3 3 := by decide +kernel
theorem uAll7 : uline7.all (go 0) = true := by
  change (uline7.drop 0).all (go 0) = true
  apply joinSlice hu7_0
  apply joinSlice hu7_3
  exact endSlices (by decide +kernel)
theorem pass7 : okChild 1 s7 = true := nextSplit _ (by decide +kernel) bAll7 uAll7
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline8 := bKids s8
theorem hb8_0 : sliceOK bline8 (go 1) 0 3 := by decide +kernel
theorem hb8_3 : sliceOK bline8 (go 1) 3 3 := by decide +kernel
theorem hb8_6 : sliceOK bline8 (go 1) 6 3 := by decide +kernel
theorem hb8_9 : sliceOK bline8 (go 1) 9 3 := by decide +kernel
theorem hb8_12 : sliceOK bline8 (go 1) 12 3 := by decide +kernel
theorem hb8_15 : sliceOK bline8 (go 1) 15 3 := by decide +kernel
theorem hb8_18 : sliceOK bline8 (go 1) 18 3 := by decide +kernel
theorem bAll8 : bline8.all (go 1) = true := by
  change (bline8.drop 0).all (go 1) = true
  apply joinSlice hb8_0
  apply joinSlice hb8_3
  apply joinSlice hb8_6
  apply joinSlice hb8_9
  apply joinSlice hb8_12
  apply joinSlice hb8_15
  apply joinSlice hb8_18
  exact endSlices (by decide +kernel)
def uline8 := uKids s8
theorem hu8_0 : sliceOK uline8 (go 0) 0 3 := by decide +kernel
theorem hu8_3 : sliceOK uline8 (go 0) 3 3 := by decide +kernel
theorem uAll8 : uline8.all (go 0) = true := by
  change (uline8.drop 0).all (go 0) = true
  apply joinSlice hu8_0
  apply joinSlice hu8_3
  exact endSlices (by decide +kernel)
theorem pass8 : okChild 1 s8 = true := nextSplit _ (by decide +kernel) bAll8 uAll8
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline9 := bKids s9
theorem hb9_0 : sliceOK bline9 (go 1) 0 3 := by decide +kernel
theorem hb9_3 : sliceOK bline9 (go 1) 3 3 := by decide +kernel
theorem hb9_6 : sliceOK bline9 (go 1) 6 3 := by decide +kernel
theorem hb9_9 : sliceOK bline9 (go 1) 9 3 := by decide +kernel
theorem hb9_12 : sliceOK bline9 (go 1) 12 3 := by decide +kernel
theorem hb9_15 : sliceOK bline9 (go 1) 15 3 := by decide +kernel
theorem hb9_18 : sliceOK bline9 (go 1) 18 3 := by decide +kernel
theorem bAll9 : bline9.all (go 1) = true := by
  change (bline9.drop 0).all (go 1) = true
  apply joinSlice hb9_0
  apply joinSlice hb9_3
  apply joinSlice hb9_6
  apply joinSlice hb9_9
  apply joinSlice hb9_12
  apply joinSlice hb9_15
  apply joinSlice hb9_18
  exact endSlices (by decide +kernel)
def uline9 := uKids s9
theorem hu9_0 : sliceOK uline9 (go 0) 0 3 := by decide +kernel
theorem hu9_3 : sliceOK uline9 (go 0) 3 3 := by decide +kernel
theorem uAll9 : uline9.all (go 0) = true := by
  change (uline9.drop 0).all (go 0) = true
  apply joinSlice hu9_0
  apply joinSlice hu9_3
  exact endSlices (by decide +kernel)
theorem pass9 : okChild 1 s9 = true := nextSplit _ (by decide +kernel) bAll9 uAll9
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass10 : okChild 1 s10 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline11 := bKids s11
theorem hb11_0 : sliceOK bline11 (go 1) 0 3 := by decide +kernel
theorem hb11_3 : sliceOK bline11 (go 1) 3 3 := by decide +kernel
theorem hb11_6 : sliceOK bline11 (go 1) 6 3 := by decide +kernel
theorem hb11_9 : sliceOK bline11 (go 1) 9 3 := by decide +kernel
theorem bAll11 : bline11.all (go 1) = true := by
  change (bline11.drop 0).all (go 1) = true
  apply joinSlice hb11_0
  apply joinSlice hb11_3
  apply joinSlice hb11_6
  apply joinSlice hb11_9
  exact endSlices (by decide +kernel)
def uline11 := uKids s11
theorem hu11_0 : sliceOK uline11 (go 0) 0 3 := by decide +kernel
theorem hu11_3 : sliceOK uline11 (go 0) 3 3 := by decide +kernel
theorem uAll11 : uline11.all (go 0) = true := by
  change (uline11.drop 0).all (go 0) = true
  apply joinSlice hu11_0
  apply joinSlice hu11_3
  exact endSlices (by decide +kernel)
theorem pass11 : okChild 1 s11 = true := nextSplit _ (by decide +kernel) bAll11 uAll11
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass12 : okChild 1 s12 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass13 : okChild 1 s13 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline14 := bKids s14
theorem hb14_0 : sliceOK bline14 (go 1) 0 3 := by decide +kernel
theorem hb14_3 : sliceOK bline14 (go 1) 3 3 := by decide +kernel
theorem hb14_6 : sliceOK bline14 (go 1) 6 3 := by decide +kernel
theorem hb14_9 : sliceOK bline14 (go 1) 9 3 := by decide +kernel
theorem hb14_12 : sliceOK bline14 (go 1) 12 3 := by decide +kernel
theorem hb14_15 : sliceOK bline14 (go 1) 15 3 := by decide +kernel
theorem hb14_18 : sliceOK bline14 (go 1) 18 3 := by decide +kernel
theorem hb14_21 : sliceOK bline14 (go 1) 21 3 := by decide +kernel
theorem bAll14 : bline14.all (go 1) = true := by
  change (bline14.drop 0).all (go 1) = true
  apply joinSlice hb14_0
  apply joinSlice hb14_3
  apply joinSlice hb14_6
  apply joinSlice hb14_9
  apply joinSlice hb14_12
  apply joinSlice hb14_15
  apply joinSlice hb14_18
  apply joinSlice hb14_21
  exact endSlices (by decide +kernel)
def uline14 := uKids s14
theorem hu14_0 : sliceOK uline14 (go 0) 0 3 := by decide +kernel
theorem hu14_3 : sliceOK uline14 (go 0) 3 3 := by decide +kernel
theorem uAll14 : uline14.all (go 0) = true := by
  change (uline14.drop 0).all (go 0) = true
  apply joinSlice hu14_0
  apply joinSlice hu14_3
  exact endSlices (by decide +kernel)
theorem pass14 : okChild 1 s14 = true := nextSplit _ (by decide +kernel) bAll14 uAll14
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline15 := bKids s15
theorem hb15_0 : sliceOK bline15 (go 1) 0 3 := by decide +kernel
theorem hb15_3 : sliceOK bline15 (go 1) 3 3 := by decide +kernel
theorem hb15_6 : sliceOK bline15 (go 1) 6 3 := by decide +kernel
theorem hb15_9 : sliceOK bline15 (go 1) 9 3 := by decide +kernel
theorem hb15_12 : sliceOK bline15 (go 1) 12 3 := by decide +kernel
theorem hb15_15 : sliceOK bline15 (go 1) 15 3 := by decide +kernel
theorem hb15_18 : sliceOK bline15 (go 1) 18 3 := by decide +kernel
theorem hb15_21 : sliceOK bline15 (go 1) 21 3 := by decide +kernel
theorem hb15_24 : sliceOK bline15 (go 1) 24 3 := by decide +kernel
theorem bAll15 : bline15.all (go 1) = true := by
  change (bline15.drop 0).all (go 1) = true
  apply joinSlice hb15_0
  apply joinSlice hb15_3
  apply joinSlice hb15_6
  apply joinSlice hb15_9
  apply joinSlice hb15_12
  apply joinSlice hb15_15
  apply joinSlice hb15_18
  apply joinSlice hb15_21
  apply joinSlice hb15_24
  exact endSlices (by decide +kernel)
def uline15 := uKids s15
theorem hu15_0 : sliceOK uline15 (go 0) 0 3 := by decide +kernel
theorem hu15_3 : sliceOK uline15 (go 0) 3 3 := by decide +kernel
theorem uAll15 : uline15.all (go 0) = true := by
  change (uline15.drop 0).all (go 0) = true
  apply joinSlice hu15_0
  apply joinSlice hu15_3
  exact endSlices (by decide +kernel)
theorem pass15 : okChild 1 s15 = true := nextSplit _ (by decide +kernel) bAll15 uAll15
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass16 : okChild 1 s16 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline17 := bKids s17
theorem hb17_0 : sliceOK bline17 (go 1) 0 3 := by decide +kernel
theorem hb17_3 : sliceOK bline17 (go 1) 3 3 := by decide +kernel
theorem hb17_6 : sliceOK bline17 (go 1) 6 3 := by decide +kernel
theorem hb17_9 : sliceOK bline17 (go 1) 9 3 := by decide +kernel
theorem hb17_12 : sliceOK bline17 (go 1) 12 3 := by decide +kernel
theorem hb17_15 : sliceOK bline17 (go 1) 15 3 := by decide +kernel
theorem hb17_18 : sliceOK bline17 (go 1) 18 3 := by decide +kernel
theorem bAll17 : bline17.all (go 1) = true := by
  change (bline17.drop 0).all (go 1) = true
  apply joinSlice hb17_0
  apply joinSlice hb17_3
  apply joinSlice hb17_6
  apply joinSlice hb17_9
  apply joinSlice hb17_12
  apply joinSlice hb17_15
  apply joinSlice hb17_18
  exact endSlices (by decide +kernel)
def uline17 := uKids s17
theorem hu17_0 : sliceOK uline17 (go 0) 0 3 := by decide +kernel
theorem hu17_3 : sliceOK uline17 (go 0) 3 3 := by decide +kernel
theorem uAll17 : uline17.all (go 0) = true := by
  change (uline17.drop 0).all (go 0) = true
  apply joinSlice hu17_0
  apply joinSlice hu17_3
  exact endSlices (by decide +kernel)
theorem pass17 : okChild 1 s17 = true := nextSplit _ (by decide +kernel) bAll17 uAll17
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline18 := bKids s18
theorem hb18_0 : sliceOK bline18 (go 1) 0 3 := by decide +kernel
theorem hb18_3 : sliceOK bline18 (go 1) 3 3 := by decide +kernel
theorem hb18_6 : sliceOK bline18 (go 1) 6 3 := by decide +kernel
theorem hb18_9 : sliceOK bline18 (go 1) 9 3 := by decide +kernel
theorem hb18_12 : sliceOK bline18 (go 1) 12 3 := by decide +kernel
theorem hb18_15 : sliceOK bline18 (go 1) 15 3 := by decide +kernel
theorem hb18_18 : sliceOK bline18 (go 1) 18 3 := by decide +kernel
theorem hb18_21 : sliceOK bline18 (go 1) 21 3 := by decide +kernel
theorem bAll18 : bline18.all (go 1) = true := by
  change (bline18.drop 0).all (go 1) = true
  apply joinSlice hb18_0
  apply joinSlice hb18_3
  apply joinSlice hb18_6
  apply joinSlice hb18_9
  apply joinSlice hb18_12
  apply joinSlice hb18_15
  apply joinSlice hb18_18
  apply joinSlice hb18_21
  exact endSlices (by decide +kernel)
def uline18 := uKids s18
theorem hu18_0 : sliceOK uline18 (go 0) 0 3 := by decide +kernel
theorem hu18_3 : sliceOK uline18 (go 0) 3 3 := by decide +kernel
theorem uAll18 : uline18.all (go 0) = true := by
  change (uline18.drop 0).all (go 0) = true
  apply joinSlice hu18_0
  apply joinSlice hu18_3
  exact endSlices (by decide +kernel)
theorem pass18 : okChild 1 s18 = true := nextSplit _ (by decide +kernel) bAll18 uAll18
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline19 := bKids s19
theorem hb19_0 : sliceOK bline19 (go 1) 0 3 := by decide +kernel
theorem hb19_3 : sliceOK bline19 (go 1) 3 3 := by decide +kernel
theorem hb19_6 : sliceOK bline19 (go 1) 6 3 := by decide +kernel
theorem hb19_9 : sliceOK bline19 (go 1) 9 3 := by decide +kernel
theorem hb19_12 : sliceOK bline19 (go 1) 12 3 := by decide +kernel
theorem hb19_15 : sliceOK bline19 (go 1) 15 3 := by decide +kernel
theorem hb19_18 : sliceOK bline19 (go 1) 18 3 := by decide +kernel
theorem bAll19 : bline19.all (go 1) = true := by
  change (bline19.drop 0).all (go 1) = true
  apply joinSlice hb19_0
  apply joinSlice hb19_3
  apply joinSlice hb19_6
  apply joinSlice hb19_9
  apply joinSlice hb19_12
  apply joinSlice hb19_15
  apply joinSlice hb19_18
  exact endSlices (by decide +kernel)
def uline19 := uKids s19
theorem hu19_0 : sliceOK uline19 (go 0) 0 3 := by decide +kernel
theorem hu19_3 : sliceOK uline19 (go 0) 3 3 := by decide +kernel
theorem uAll19 : uline19.all (go 0) = true := by
  change (uline19.drop 0).all (go 0) = true
  apply joinSlice hu19_0
  apply joinSlice hu19_3
  exact endSlices (by decide +kernel)
theorem pass19 : okChild 1 s19 = true := nextSplit _ (by decide +kernel) bAll19 uAll19
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass20 : okChild 1 s20 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline21 := bKids s21
theorem hb21_0 : sliceOK bline21 (go 1) 0 3 := by decide +kernel
theorem hb21_3 : sliceOK bline21 (go 1) 3 3 := by decide +kernel
theorem hb21_6 : sliceOK bline21 (go 1) 6 3 := by decide +kernel
theorem hb21_9 : sliceOK bline21 (go 1) 9 3 := by decide +kernel
theorem bAll21 : bline21.all (go 1) = true := by
  change (bline21.drop 0).all (go 1) = true
  apply joinSlice hb21_0
  apply joinSlice hb21_3
  apply joinSlice hb21_6
  apply joinSlice hb21_9
  exact endSlices (by decide +kernel)
def uline21 := uKids s21
theorem hu21_0 : sliceOK uline21 (go 0) 0 3 := by decide +kernel
theorem hu21_3 : sliceOK uline21 (go 0) 3 3 := by decide +kernel
theorem uAll21 : uline21.all (go 0) = true := by
  change (uline21.drop 0).all (go 0) = true
  apply joinSlice hu21_0
  apply joinSlice hu21_3
  exact endSlices (by decide +kernel)
theorem pass21 : okChild 1 s21 = true := nextSplit _ (by decide +kernel) bAll21 uAll21
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass22 : okChild 1 s22 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline23 := bKids s23
theorem hb23_0 : sliceOK bline23 (go 1) 0 3 := by decide +kernel
theorem hb23_3 : sliceOK bline23 (go 1) 3 3 := by decide +kernel
theorem hb23_6 : sliceOK bline23 (go 1) 6 3 := by decide +kernel
theorem hb23_9 : sliceOK bline23 (go 1) 9 3 := by decide +kernel
theorem hb23_12 : sliceOK bline23 (go 1) 12 3 := by decide +kernel
theorem hb23_15 : sliceOK bline23 (go 1) 15 3 := by decide +kernel
theorem hb23_18 : sliceOK bline23 (go 1) 18 3 := by decide +kernel
theorem hb23_21 : sliceOK bline23 (go 1) 21 3 := by decide +kernel
theorem hb23_24 : sliceOK bline23 (go 1) 24 3 := by decide +kernel
theorem bAll23 : bline23.all (go 1) = true := by
  change (bline23.drop 0).all (go 1) = true
  apply joinSlice hb23_0
  apply joinSlice hb23_3
  apply joinSlice hb23_6
  apply joinSlice hb23_9
  apply joinSlice hb23_12
  apply joinSlice hb23_15
  apply joinSlice hb23_18
  apply joinSlice hb23_21
  apply joinSlice hb23_24
  exact endSlices (by decide +kernel)
def uline23 := uKids s23
theorem hu23_0 : sliceOK uline23 (go 0) 0 3 := by decide +kernel
theorem hu23_3 : sliceOK uline23 (go 0) 3 3 := by decide +kernel
theorem uAll23 : uline23.all (go 0) = true := by
  change (uline23.drop 0).all (go 0) = true
  apply joinSlice hu23_0
  apply joinSlice hu23_3
  exact endSlices (by decide +kernel)
theorem pass23 : okChild 1 s23 = true := nextSplit _ (by decide +kernel) bAll23 uAll23
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline24 := bKids s24
theorem hb24_0 : sliceOK bline24 (go 1) 0 3 := by decide +kernel
theorem hb24_3 : sliceOK bline24 (go 1) 3 3 := by decide +kernel
theorem hb24_6 : sliceOK bline24 (go 1) 6 3 := by decide +kernel
theorem hb24_9 : sliceOK bline24 (go 1) 9 3 := by decide +kernel
theorem hb24_12 : sliceOK bline24 (go 1) 12 3 := by decide +kernel
theorem bAll24 : bline24.all (go 1) = true := by
  change (bline24.drop 0).all (go 1) = true
  apply joinSlice hb24_0
  apply joinSlice hb24_3
  apply joinSlice hb24_6
  apply joinSlice hb24_9
  apply joinSlice hb24_12
  exact endSlices (by decide +kernel)
def uline24 := uKids s24
theorem hu24_0 : sliceOK uline24 (go 0) 0 3 := by decide +kernel
theorem hu24_3 : sliceOK uline24 (go 0) 3 3 := by decide +kernel
theorem uAll24 : uline24.all (go 0) = true := by
  change (uline24.drop 0).all (go 0) = true
  apply joinSlice hu24_0
  apply joinSlice hu24_3
  exact endSlices (by decide +kernel)
theorem pass24 : okChild 1 s24 = true := nextSplit _ (by decide +kernel) bAll24 uAll24
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline25 := bKids s25
theorem hb25_0 : sliceOK bline25 (go 1) 0 3 := by decide +kernel
theorem hb25_3 : sliceOK bline25 (go 1) 3 3 := by decide +kernel
theorem hb25_6 : sliceOK bline25 (go 1) 6 3 := by decide +kernel
theorem hb25_9 : sliceOK bline25 (go 1) 9 3 := by decide +kernel
theorem hb25_12 : sliceOK bline25 (go 1) 12 3 := by decide +kernel
theorem hb25_15 : sliceOK bline25 (go 1) 15 3 := by decide +kernel
theorem hb25_18 : sliceOK bline25 (go 1) 18 3 := by decide +kernel
theorem bAll25 : bline25.all (go 1) = true := by
  change (bline25.drop 0).all (go 1) = true
  apply joinSlice hb25_0
  apply joinSlice hb25_3
  apply joinSlice hb25_6
  apply joinSlice hb25_9
  apply joinSlice hb25_12
  apply joinSlice hb25_15
  apply joinSlice hb25_18
  exact endSlices (by decide +kernel)
def uline25 := uKids s25
theorem hu25_0 : sliceOK uline25 (go 0) 0 3 := by decide +kernel
theorem hu25_3 : sliceOK uline25 (go 0) 3 3 := by decide +kernel
theorem uAll25 : uline25.all (go 0) = true := by
  change (uline25.drop 0).all (go 0) = true
  apply joinSlice hu25_0
  apply joinSlice hu25_3
  exact endSlices (by decide +kernel)
theorem pass25 : okChild 1 s25 = true := nextSplit _ (by decide +kernel) bAll25 uAll25
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline26 := bKids s26
theorem hb26_0 : sliceOK bline26 (go 1) 0 3 := by decide +kernel
theorem hb26_3 : sliceOK bline26 (go 1) 3 3 := by decide +kernel
theorem bAll26 : bline26.all (go 1) = true := by
  change (bline26.drop 0).all (go 1) = true
  apply joinSlice hb26_0
  apply joinSlice hb26_3
  exact endSlices (by decide +kernel)
def uline26 := uKids s26
theorem hu26_0 : sliceOK uline26 (go 0) 0 3 := by decide +kernel
theorem hu26_3 : sliceOK uline26 (go 0) 3 3 := by decide +kernel
theorem uAll26 : uline26.all (go 0) = true := by
  change (uline26.drop 0).all (go 0) = true
  apply joinSlice hu26_0
  apply joinSlice hu26_3
  exact endSlices (by decide +kernel)
theorem pass26 : okChild 1 s26 = true := nextSplit _ (by decide +kernel) bAll26 uAll26
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass27 : okChild 1 s27 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline28 := bKids s28
theorem hb28_0 : sliceOK bline28 (go 1) 0 3 := by decide +kernel
theorem hb28_3 : sliceOK bline28 (go 1) 3 3 := by decide +kernel
theorem hb28_6 : sliceOK bline28 (go 1) 6 3 := by decide +kernel
theorem hb28_9 : sliceOK bline28 (go 1) 9 3 := by decide +kernel
theorem hb28_12 : sliceOK bline28 (go 1) 12 3 := by decide +kernel
theorem hb28_15 : sliceOK bline28 (go 1) 15 3 := by decide +kernel
theorem hb28_18 : sliceOK bline28 (go 1) 18 3 := by decide +kernel
theorem hb28_21 : sliceOK bline28 (go 1) 21 3 := by decide +kernel
theorem bAll28 : bline28.all (go 1) = true := by
  change (bline28.drop 0).all (go 1) = true
  apply joinSlice hb28_0
  apply joinSlice hb28_3
  apply joinSlice hb28_6
  apply joinSlice hb28_9
  apply joinSlice hb28_12
  apply joinSlice hb28_15
  apply joinSlice hb28_18
  apply joinSlice hb28_21
  exact endSlices (by decide +kernel)
def uline28 := uKids s28
theorem hu28_0 : sliceOK uline28 (go 0) 0 3 := by decide +kernel
theorem hu28_3 : sliceOK uline28 (go 0) 3 3 := by decide +kernel
theorem hu28_6 : sliceOK uline28 (go 0) 6 3 := by decide +kernel
theorem uAll28 : uline28.all (go 0) = true := by
  change (uline28.drop 0).all (go 0) = true
  apply joinSlice hu28_0
  apply joinSlice hu28_3
  apply joinSlice hu28_6
  exact endSlices (by decide +kernel)
theorem pass28 : okChild 1 s28 = true := nextSplit _ (by decide +kernel) bAll28 uAll28
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline29 := bKids s29
theorem hb29_0 : sliceOK bline29 (go 1) 0 3 := by decide +kernel
theorem hb29_3 : sliceOK bline29 (go 1) 3 3 := by decide +kernel
theorem hb29_6 : sliceOK bline29 (go 1) 6 3 := by decide +kernel
theorem hb29_9 : sliceOK bline29 (go 1) 9 3 := by decide +kernel
theorem hb29_12 : sliceOK bline29 (go 1) 12 3 := by decide +kernel
theorem hb29_15 : sliceOK bline29 (go 1) 15 3 := by decide +kernel
theorem hb29_18 : sliceOK bline29 (go 1) 18 3 := by decide +kernel
theorem hb29_21 : sliceOK bline29 (go 1) 21 3 := by decide +kernel
theorem bAll29 : bline29.all (go 1) = true := by
  change (bline29.drop 0).all (go 1) = true
  apply joinSlice hb29_0
  apply joinSlice hb29_3
  apply joinSlice hb29_6
  apply joinSlice hb29_9
  apply joinSlice hb29_12
  apply joinSlice hb29_15
  apply joinSlice hb29_18
  apply joinSlice hb29_21
  exact endSlices (by decide +kernel)
def uline29 := uKids s29
theorem hu29_0 : sliceOK uline29 (go 0) 0 3 := by decide +kernel
theorem hu29_3 : sliceOK uline29 (go 0) 3 3 := by decide +kernel
theorem hu29_6 : sliceOK uline29 (go 0) 6 3 := by decide +kernel
theorem uAll29 : uline29.all (go 0) = true := by
  change (uline29.drop 0).all (go 0) = true
  apply joinSlice hu29_0
  apply joinSlice hu29_3
  apply joinSlice hu29_6
  exact endSlices (by decide +kernel)
theorem pass29 : okChild 1 s29 = true := nextSplit _ (by decide +kernel) bAll29 uAll29
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
def bline30 := bKids s30
theorem hb30_0 : sliceOK bline30 (go 1) 0 3 := by decide +kernel
theorem hb30_3 : sliceOK bline30 (go 1) 3 3 := by decide +kernel
theorem hb30_6 : sliceOK bline30 (go 1) 6 3 := by decide +kernel
theorem hb30_9 : sliceOK bline30 (go 1) 9 3 := by decide +kernel
theorem hb30_12 : sliceOK bline30 (go 1) 12 3 := by decide +kernel
theorem hb30_15 : sliceOK bline30 (go 1) 15 3 := by decide +kernel
theorem hb30_18 : sliceOK bline30 (go 1) 18 3 := by decide +kernel
theorem bAll30 : bline30.all (go 1) = true := by
  change (bline30.drop 0).all (go 1) = true
  apply joinSlice hb30_0
  apply joinSlice hb30_3
  apply joinSlice hb30_6
  apply joinSlice hb30_9
  apply joinSlice hb30_12
  apply joinSlice hb30_15
  apply joinSlice hb30_18
  exact endSlices (by decide +kernel)
def uline30 := uKids s30
theorem hu30_0 : sliceOK uline30 (go 0) 0 3 := by decide +kernel
theorem hu30_3 : sliceOK uline30 (go 0) 3 3 := by decide +kernel
theorem uAll30 : uline30.all (go 0) = true := by
  change (uline30.drop 0).all (go 0) = true
  apply joinSlice hu30_0
  apply joinSlice hu30_3
  exact endSlices (by decide +kernel)
theorem pass30 : okChild 1 s30 = true := nextSplit _ (by decide +kernel) bAll30 uAll30
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass31 : okChild 1 s31 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass32 : okChild 1 s32 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass33 : okChild 1 s33 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass34 : okChild 1 s34 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass35 : okChild 1 s35 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass36 : okChild 0 s36 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass37 : okChild 0 s37 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass38 : okChild 0 s38 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass39 : okChild 0 s39 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
theorem pass40 : okChild 0 s40 = true := by decide +kernel
end PEqualNP.Outside.V_meta_124955__k14.Search.Hotspot
namespace PEqualNP.Outside.V_meta_124955__k14.Search
namespace Hotspot
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hotspotDone : !noptF 0x3fffffff 0x8615b29 0x379ea4d6 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 12 1 root.ls root.pz root.ws = true := by
  apply split
  · rw [recoverbinary]
    change List.all _ (okChild 1) = true
    simp only [List.all_cons, List.all_nil, Bool.true_and, pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,pass32,pass33,pass34,pass35]
  · rw [recoverunary]
    change List.all _ (okChild 0) = true
    simp only [List.all_cons, List.all_nil, Bool.true_and, pass36,pass37,pass38,pass39,pass40]
end Hotspot
namespace K29127x4
def job : Job := ⟨0x71c7,0x5101,0x20c6,0xfffff,0x0,0x0,0x4,[]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 29127 4 1 := job.cert (by decide +kernel) ball_nil clear
end K29127x4
theorem subG29127k4 : SubRefute 29127 4 1 := K29127x4.done
namespace K10918464x5
def job : Job := ⟨0xa69a40,0x201a00,0x868040,0xfffff,0x0,0x0,0x5,[]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 10918464 5 1 := job.cert (by decide +kernel) ball_nil clear
end K10918464x5
theorem subG10918464k5 : SubRefute 10918464 5 1 := K10918464x5.done
namespace K104025x5
def job : Job := ⟨0x19659,0x11209,0x8450,0xfffff,0x0,0x0,0x5,[]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 104025 5 1 := job.cert (by decide +kernel) ball_nil clear
end K104025x5
theorem subG104025k5 : SubRefute 104025 5 1 := K104025x5.done
namespace K54093x5
def job : Job := ⟨0xd34d,0x5309,0x8044,0x3ffff,0x0,0x0,0x5,[]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 54093 5 1 := job.cert (by decide +kernel) ball_nil clear
end K54093x5
theorem subG54093k5 : SubRefute 54093 5 1 := K54093x5.done
namespace K14110773x6
theorem via13045809 : SubRefute 13045809 5 1 := Sym.reuse [(22,9),(18,6),(23,10),(16,3),(12,0),(17,4),(17,15),(5,16)] (by decide +kernel) subG104025k5
def job : Job := ⟨0xd75035,0x415021,0x960014,0xfffffffff,0x20,0x20,0x6,[(13045809,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 14110773 6 1 := job.cert (by decide +kernel) (ball_cons via13045809 ball_nil) clear
end K14110773x6
theorem subG14110773k6 : SubRefute 14110773 6 1 := K14110773x6.done
namespace K62415x6
def job : Job := ⟨0xf3cf,0x5309,0xa0c6,0xfffffffff,0x20,0x20,0x6,[(54093,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 62415 6 1 := job.cert (by decide +kernel) (ball_cons subG54093k5 ball_nil) clear
end K62415x6
theorem subG62415k6 : SubRefute 62415 6 1 := K62415x6.done
namespace K1006878780x6
theorem via939753528 : SubRefute 0x38038038 5 1 := Sym.reuse [(27,21),(28,18),(29,23),(16,12),(3,9),(4,6),(5,11)] (by decide +kernel) subG10918464k5
theorem via738377772 : SubRefute 0x2c02c02c 5 1 := Sym.reuse [(27,21),(26,18),(29,23),(14,12),(3,9),(2,6),(5,11)] (by decide +kernel) subG10918464k5
def job : Job := ⟨0x3c03c03c,0x8014028,0x34028014,0x7ffffffff,0x820,0x820,0x6,[(0x2c02c02c,6),(0x38038038,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x3c03c03c 6 1 := job.cert (by decide +kernel) (ball_cons via738377772 (ball_cons via939753528 ball_nil)) clear
end K1006878780x6
theorem subG1006878780k6 : SubRefute 0x3c03c03c 6 1 := K1006878780x6.done
namespace K3993615x6
theorem via2928651 : SubRefute 2928651 4 1 := Sym.reuse [(1,13),(19,7),(0,12),(18,6),(3,14),(15,2),(21,8)] (by decide +kernel) subG29127k4
theorem via3461133 : SubRefute 3461133 5 1 := Sym.reuse [(21,9),(18,6),(20,10),(2,4),(14,16)] (by decide +kernel) subG104025k5
def job : Job := ⟨0x3cf00f,0x205009,0x1ca006,0x7ffffffff,0x820,0x860,0x6,[(3461133,6),(2928651,5)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 3993615 6 1 := job.cert (by decide +kernel) (ball_cons via3461133 (ball_cons via2928651 ball_nil)) clear
end K3993615x6
theorem subG3993615k6 : SubRefute 3993615 6 1 := K3993615x6.done
namespace K10918505x6
def job : Job := ⟨0xa69a69,0x201a29,0x868040,0x7ffffffff,0x20,0x20,0x6,[(10918464,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 10918505 6 1 := job.cert (by decide +kernel) (ball_cons subG10918464k5 ball_nil) clear
end K10918505x6
theorem subG10918505k6 : SubRefute 10918505 6 1 := K10918505x6.done
namespace K95703x5
def job : Job := ⟨0x175d7,0x15101,0x24d6,0x7ffffffff,0x20,0x20,0x5,[(29127,5)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 95703 5 1 := job.cert (by decide +kernel) (ball_cons subG29127k4 ball_nil) clear
end K95703x5
theorem subG95703k5 : SubRefute 95703 5 1 := K95703x5.done
namespace K237177x6
theorem via203889 : SubRefute 203889 5 1 := Sym.reuse [(11,9),(5,3),(17,15)] (by decide +kernel) subG104025k5
def job : Job := ⟨0x39e79,0x11a29,0x28450,0x7ffffffff,0x820,0x820,0x6,[(104025,6),(203889,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 237177 6 1 := job.cert (by decide +kernel) (ball_cons subG104025k5 (ball_cons via203889 ball_nil)) clear
end K237177x6
theorem subG237177k6 : SubRefute 237177 6 1 := K237177x6.done
namespace K120669x6
def job : Job := ⟨0x1d75d,0x15309,0x8454,0x7ffffffff,0x20,0x20,0x6,[(54093,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 120669 6 1 := job.cert (by decide +kernel) (ball_cons subG54093k5 ball_nil) clear
end K120669x6
theorem subG120669k6 : SubRefute 120669 6 1 := K120669x6.done
namespace K11799405x5
theorem via9701733 : SubRefute 9701733 4 1 := Sym.reuse [(23,13),(18,1),(20,7),(5,12),(2,6),(11,14)] (by decide +kernel) subG29127k4
def job : Job := ⟨0xb40b6d,0x200b29,0x940044,0x7ffffffff,0x20,0x20,0x5,[(9701733,5)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 11799405 5 1 := job.cert (by decide +kernel) (ball_cons via9701733 ball_nil) clear
end K11799405x5
theorem subG11799405k5 : SubRefute 11799405 5 1 := K11799405x5.done
namespace K5592405x5
def job : Job := ⟨0x555555,0x415101,0x140454,0xfffffffff,0x0,0x0,0x5,[]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 5592405 5 1 := job.cert (by decide +kernel) ball_nil clear
end K5592405x5
theorem subG5592405k5 : SubRefute 5592405 5 1 := K5592405x5.done
namespace K13048945x7
theorem via13048896 : SubRefute 13048896 5 1 := Sym.reuse [(22,21),(23,18),(10,15),(11,12),(6,17),(16,9)] (by decide +kernel) subG10918464k5
theorem via13045809 : SubRefute 13045809 5 1 := Sym.reuse [(22,9),(18,6),(23,10),(16,3),(12,0),(17,4),(17,15),(5,16)] (by decide +kernel) subG104025k5
theorem via12848241 : SubRefute 12848241 5 1 := Sym.reuse [(11,21),(10,18),(6,23),(6,15),(22,12),(10,17),(5,9),(4,6),(0,11)] (by decide +kernel) subG10918464k5
theorem via203889 : SubRefute 203889 5 1 := Sym.reuse [(11,9),(5,3),(17,15)] (by decide +kernel) subG104025k5
def job : Job := ⟨0xc71c71,0x411821,0x860450,0xfffffffff,0x820820,0x861861,0x7,[(203889,6),(12848241,6),(13045809,6),(13048896,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 13048945 7 1 := job.cert (by decide +kernel) (ball_cons via203889 (ball_cons via12848241 (ball_cons via13045809 (ball_cons via13048896 ball_nil)))) clear
end K13048945x7
theorem subG13048945k7 : SubRefute 13048945 7 1 := K13048945x7.done
namespace K13897077x6
theorem via13634868 : SubRefute 13634868 5 1 := Sym.reuse [(5,21),(4,18),(2,23),(2,15),(22,12),(20,17),(11,9),(10,6),(8,11)] (by decide +kernel) subG10918464k5
theorem via12848241 : SubRefute 12848241 5 1 := Sym.reuse [(11,21),(10,18),(6,23),(6,15),(22,12),(10,17),(5,9),(4,6),(0,11)] (by decide +kernel) subG10918464k5
def job : Job := ⟨0xd40d75,0x400921,0x940454,0x7ffffffff,0x820,0x820,0x6,[(12848241,6),(13634868,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 13897077 6 1 := job.cert (by decide +kernel) (ball_cons via12848241 (ball_cons via13634868 ball_nil)) clear
end K13897077x6
theorem subG13897077k6 : SubRefute 13897077 6 1 := K13897077x6.done
namespace K11274987x4
def job : Job := ⟨0xac0aeb,0x200a29,0x8c00c2,0xfffffffff,0x0,0x0,0x4,[]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 11274987 4 1 := job.cert (by decide +kernel) ball_nil clear
end K11274987x4
theorem subG11274987k4 : SubRefute 11274987 4 1 := K11274987x4.done
namespace K954437176x7
theorem via14913080 : SubRefute 14913080 6 1 := Sym.reuse [(5,9),(23,6),(17,10),(21,0),(15,4),(22,12)] (by decide +kernel) subG237177k6
def job : Job := ⟨0x38e38e38,0x8610a28,0x30828410,0xffffffffffffff,0x20,0x20,0x7,[(14913080,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x38e38e38 7 1 := job.cert (by decide +kernel) (ball_cons via14913080 ball_nil) clear
end K954437176x7
theorem subG954437176k7 : SubRefute 0x38e38e38 7 1 := K954437176x7.done
namespace K253821x7
def job : Job := ⟨0x3df7d,0x15b29,0x28454,0x3fffffffffffff,0x20,0x20,0x7,[(120669,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 253821 7 1 := job.cert (by decide +kernel) (ball_cons subG120669k6 ball_nil) clear
end K253821x7
theorem subG253821k7 : SubRefute 253821 7 1 := K253821x7.done
namespace K15994749x7
theorem via14945913 : SubRefute 14945913 6 1 := Sym.reuse [(9,5),(10,17),(6,23),(21,0),(22,12),(4,15)] (by decide +kernel) subG10918505k6
def job : Job := ⟨0xf40f7d,0x600b29,0x940454,0xffffffffffffff,0x820,0x820,0x7,[(13897077,7),(14945913,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 15994749 7 1 := job.cert (by decide +kernel) (ball_cons subG13897077k6 (ball_cons via14945913 ball_nil)) clear
end K15994749x7
theorem subG15994749k7 : SubRefute 15994749 7 1 := K15994749x7.done
namespace K221565773x7
theorem via3461952 : SubRefute 3461952 5 1 := Sym.reuse [(21,9),(20,6),(18,10),(21,3),(8,0),(20,4),(14,12),(14,16)] (by decide +kernel) subG104025k5
theorem via3461133 : SubRefute 3461133 5 1 := Sym.reuse [(21,9),(18,6),(20,10),(2,4),(14,16)] (by decide +kernel) subG104025k5
theorem via218157901 : SubRefute 0xd00d34d 6 1 := Sym.reuse [(12,3),(6,2),(24,4),(14,9),(26,10),(27,16)] (by decide +kernel) subG120669k6
def job : Job := ⟨0xd34d34d,0x8205309,0x5148044,0xffffffffffffff,0x20820,0x21860,0x7,[(0xd00d34d,7),(3461133,6),(3461952,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0xd34d34d 7 1 := job.cert (by decide +kernel) (ball_cons via218157901 (ball_cons via3461133 (ball_cons via3461952 ball_nil))) clear
end K221565773x7
theorem subG221565773k7 : SubRefute 0xd34d34d 7 1 := K221565773x7.done
namespace K12513327x7
def job : Job := ⟨0xbef02f,0x205029,0x9ea006,0x3fffffffffffff,0x20,0x20,0x7,[(3993615,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 12513327 7 1 := job.cert (by decide +kernel) (ball_cons subG3993615k6 ball_nil) clear
end K12513327x7
theorem subG12513327k7 : SubRefute 12513327 7 1 := K12513327x7.done
namespace K128991x7
def job : Job := ⟨0x1f7df,0x15309,0xa4d6,0xffffffffffffff,0x20,0x20,0x7,[(62415,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 128991 7 1 := job.cert (by decide +kernel) (ball_cons subG62415k6 ball_nil) clear
end K128991x7
theorem subG128991k7 : SubRefute 128991 7 1 := K128991x7.done
namespace K15179385x8
theorem via15175737 : SubRefute 15175737 6 1 := Sym.reuse [(16,3),(12,0),(15,2),(17,4),(22,9),(18,6),(21,8),(23,10),(17,15),(16,14),(5,16)] (by decide +kernel) subG120669k6
theorem via14945913 : SubRefute 14945913 6 1 := Sym.reuse [(9,5),(10,17),(6,23),(21,0),(22,12),(4,15)] (by decide +kernel) subG10918505k6
theorem via14913080 : SubRefute 14913080 6 1 := Sym.reuse [(5,9),(23,6),(17,10),(21,0),(15,4),(22,12)] (by decide +kernel) subG237177k6
theorem via6657625 : SubRefute 6657625 6 1 := Sym.reuse [(12,3),(18,2),(6,4),(16,9),(22,8),(21,14)] (by decide +kernel) subG120669k6
theorem via15179328 : SubRefute 15179328 7 1 := Sym.reuse [(21,0),(22,12),(23,6),(9,5),(10,17),(15,4)] (by decide +kernel) subG13048945k7
def job : Job := ⟨0xe79e79,0x611a29,0x868450,0x7fffffffffffffff,0x820820820820,0x861861861820,0x8,[(13048945,8),(15179328,8),(237177,7),(6657625,7),(10918505,7),(14913080,7),(14945913,7),(15175737,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 15179385 8 1 := job.cert (by decide +kernel) (ball_cons subG13048945k7 (ball_cons via15179328 (ball_cons subG237177k6 (ball_cons via6657625 (ball_cons subG10918505k6 (ball_cons via14913080 (ball_cons via14945913 (ball_cons via15175737 ball_nil)))))))) clear
end K15179385x8
theorem subG15179385k8 : SubRefute 15179385 8 1 := K15179385x8.done
namespace K971477049x7
theorem via15175737 : SubRefute 15175737 6 1 := Sym.reuse [(16,3),(12,0),(15,2),(17,4),(22,9),(18,6),(21,8),(23,10),(17,15),(16,14),(5,16)] (by decide +kernel) subG120669k6
def job : Job := ⟨0x39e79039,0x8611029,0x31868010,0xffffffffffffffff,0x20,0x20,0x7,[(15175737,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x39e79039 7 1 := job.cert (by decide +kernel) (ball_cons via15175737 ball_nil) clear
end K971477049x7
theorem subG971477049k7 : SubRefute 0x39e79039 7 1 := K971477049x7.done
namespace K56922213749x8
theorem via56922213696 : SubRefute 0xd40d40d40 6 1 := Sym.reuse [(22,27),(18,29),(20,26),(23,28),(34,3),(30,5),(32,2),(35,4),(10,15),(6,17),(8,14),(11,16)] (by decide +kernel) subG1006878780k6
theorem via56922210357 : SubRefute 0xd40d40035 6 1 := Sym.reuse [(22,21),(23,20),(23,19),(34,3),(30,0),(35,2),(32,1),(4,15),(30,12),(5,14),(35,13)] (by decide +kernel) subG3993615k6
theorem via55848209716 : SubRefute 0xd00d00d34 6 1 := Sym.reuse [(8,27),(2,29),(20,26),(32,28),(11,3),(23,2),(35,4),(10,15),(35,17),(22,14),(34,16)] (by decide +kernel) subG1006878780k6
theorem via39738149221 : SubRefute 0x940940965 6 1 := Sym.reuse [(8,21),(2,18),(32,20),(32,19),(11,3),(5,0),(35,2),(23,1),(6,15),(5,12),(30,14),(35,13)] (by decide +kernel) subG3993615k6
theorem via22554084693 : SubRefute 0x540540555 6 1 := Sym.reuse [(8,22),(32,23),(2,18),(6,4),(30,5),(34,11)] (by decide +kernel) subG13897077k6
theorem via56908320117 : SubRefute 0xd40000d75 7 1 := Sym.reuse [(5,12),(4,6),(2,18),(30,5),(35,17),(34,11),(32,23),(34,16),(8,22)] (by decide +kernel) subG13048945k7
theorem via52626197617 : SubRefute 0xc40c40c71 7 1 := Sym.reuse [(30,12),(35,17),(34,16)] (by decide +kernel) subG13048945k7
def job : Job := ⟨0xd40d40d75,0x440400921,0x900940454,0x7fffffffffffffff,0x820820820820,0x861861861820,0x8,[(0xc40c40c71,8),(0xd40000d75,8),(13897077,7),(0x540540555,7),(0x940940965,7),(0xd00d00d34,7),(0xd40d40035,7),(0xd40d40d40,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0xd40d40d75 8 1 := job.cert (by decide +kernel) (ball_cons via52626197617 (ball_cons via56908320117 (ball_cons subG13897077k6 (ball_cons via22554084693 (ball_cons via39738149221 (ball_cons via55848209716 (ball_cons via56922210357 (ball_cons via56922213696 ball_nil)))))))) clear
end K56922213749x8
theorem subG56922213749k8 : SubRefute 0xd40d40d75 8 1 := K56922213749x8.done
namespace K971480640x8
theorem via688036416 : SubRefute 0x29029a40 5 1 := Sym.reuse [(27,21),(24,18),(29,23)] (by decide +kernel) subG10918464k5
theorem via426086400 : SubRefute 0x19659000 5 1 := Sym.reuse [(27,9),(28,6),(24,10),(21,3),(22,0),(18,4),(16,12)] (by decide +kernel) subG104025k5
theorem via971476992 : SubRefute 0x39e79000 6 1 := Sym.reuse [(27,21),(28,18),(24,20),(29,19),(27,3),(22,0),(28,2),(23,1),(16,12),(16,14),(17,13)] (by decide +kernel) subG3993615k6
theorem via956538432 : SubRefute 0x39039e40 6 1 := Sym.reuse [(24,26),(9,3),(11,5),(6,2),(10,4),(12,14)] (by decide +kernel) subG1006878780k6
theorem via954437120 : SubRefute 0x38e38e00 6 1 := Sym.reuse [(11,22),(23,18),(17,23),(29,20),(10,4),(11,0),(16,5),(28,2),(9,16),(21,12),(15,17),(27,14)] (by decide +kernel) subG14110773k6
theorem via15179328 : SubRefute 15179328 7 1 := Sym.reuse [(21,0),(22,12),(23,6),(9,5),(10,17),(15,4)] (by decide +kernel) subG13048945k7
def job : Job := ⟨0x39e79e40,0x8611a00,0x31868440,0x7fffffffffffffff,0x820820820,0x8a2861860,0x8,[(15179328,8),(0x38e38e00,7),(0x39039e40,7),(0x39e79000,7),(0x19659000,6),(0x29029a40,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x39e79e40 8 1 := job.cert (by decide +kernel) (ball_cons via15179328 (ball_cons via954437120 (ball_cons via956538432 (ball_cons via971476992 (ball_cons via426086400 (ball_cons via688036416 ball_nil)))))) clear
end K971480640x8
theorem subG971480640k8 : SubRefute 0x39e79e40 8 1 := K971480640x8.done
namespace K11451115x7
theorem via145635 : SubRefute 145635 4 1 := Sym.reuse [(1,13),(7,1),(5,12),(11,0),(17,6),(11,14),(17,2),(5,8)] (by decide +kernel) subG29127k4
theorem via45771 : SubRefute 45771 4 1 := Sym.reuse [(1,13),(7,1),(3,12),(9,0),(15,6),(9,14),(15,2),(3,8)] (by decide +kernel) subG29127k4
theorem via11448363 : SubRefute 11448363 5 1 := Sym.reuse [(12,0),(15,2),(17,4),(13,1),(18,6),(21,8),(23,10),(19,7),(3,14),(5,16)] (by decide +kernel) subG95703k5
def job : Job := ⟨0xaebaeb,0x201a29,0x8ea0c2,0x7fffffffffffffff,0x820820820,0x8a28a1860,0x7,[(10918505,7),(10918464,6),(11448363,6),(45771,5),(145635,5),(11274987,5)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 11451115 7 1 := job.cert (by decide +kernel) (ball_cons subG10918505k6 (ball_cons subG10918464k5 (ball_cons via11448363 (ball_cons via45771 (ball_cons via145635 (ball_cons subG11274987k4 ball_nil)))))) clear
end K11451115x7
theorem subG11451115k7 : SubRefute 11451115 7 1 := K11451115x7.done
namespace K14114165x9
theorem via13847808 : SubRefute 13847808 5 1 := Sym.reuse [(22,9),(20,6),(23,10),(16,3),(14,0),(17,4),(23,15),(8,12),(11,16)] (by decide +kernel) subG104025k5
theorem via13844532 : SubRefute 13844532 5 1 := Sym.reuse [(22,21),(23,18),(20,23),(4,15),(5,12),(2,17),(16,9),(2,6),(14,11)] (by decide +kernel) subG10918464k5
theorem via13634868 : SubRefute 13634868 5 1 := Sym.reuse [(5,21),(4,18),(2,23),(2,15),(22,12),(20,17),(11,9),(10,6),(8,11)] (by decide +kernel) subG10918464k5
theorem via13048896 : SubRefute 13048896 5 1 := Sym.reuse [(22,21),(23,18),(10,15),(11,12),(6,17),(16,9)] (by decide +kernel) subG10918464k5
theorem via13045809 : SubRefute 13045809 5 1 := Sym.reuse [(22,9),(18,6),(23,10),(16,3),(12,0),(17,4),(17,15),(5,16)] (by decide +kernel) subG104025k5
theorem via12848241 : SubRefute 12848241 5 1 := Sym.reuse [(11,21),(10,18),(6,23),(6,15),(22,12),(10,17),(5,9),(4,6),(0,11)] (by decide +kernel) subG10918464k5
theorem via216372 : SubRefute 216372 5 1 := Sym.reuse [(5,9),(2,6),(4,10),(11,3),(8,0),(17,15),(14,12)] (by decide +kernel) subG104025k5
theorem via203889 : SubRefute 203889 5 1 := Sym.reuse [(11,9),(5,3),(17,15)] (by decide +kernel) subG104025k5
theorem via153957 : SubRefute 153957 5 1 := Sym.reuse [(17,15),(5,3),(11,9)] (by decide +kernel) subG54093k5
theorem via14114112 : SubRefute 14114112 6 1 := Sym.reuse [(20,18),(10,4),(8,0),(11,5),(6,2),(14,12)] (by decide +kernel) subG14110773k6
theorem via9853285 : SubRefute 9853285 6 1 := Sym.reuse [(5,12),(11,14),(17,15),(23,13),(6,2),(5,3),(18,1),(11,9),(20,7)] (by decide +kernel) subG62415k6
theorem via220533 : SubRefute 220533 6 1 := Sym.reuse [(5,3),(11,9),(17,15)] (by decide +kernel) subG120669k6
theorem via13847860 : SubRefute 13847860 7 1 := Sym.reuse [(8,0),(14,12),(2,6),(20,18),(11,5),(10,4)] (by decide +kernel) subG13048945k7
def job : Job := ⟨0xd75d75,0x415921,0x960454,0xffffffffffffffff,0x820820820820820820820820,0x8e38e38e38e38e28a28a2861,0x9,[(13048945,8),(13847860,8),(220533,7),(9853285,7),(13897077,7),(14110773,7),(14114112,7),(153957,6),(203889,6),(216372,6),(12848241,6),(13045809,6),(13048896,6),(13634868,6),(13844532,6),(13847808,6)]⟩
def w0 : W := ⟨0x35,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0x40001000000001000000000,0x0,0x40001000000001000000000⟩
def w1 : W := ⟨0xd40,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0x1000040000000040000000,0x0,0x1000040000000040000000⟩
def w2 : W := ⟨0x35000,0xffffff00000000,0x1010101010101010,0xefefef00000000,0x10efefef10101010,0x40001000000001000000,0x0,0x40001000000001000000⟩
def w3 : W := ⟨0xd40000,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0x41040000001000,0x0,0x41040000001000⟩
def w4 : W := ⟨0x41041,0xff000000ff,0x2424242424242424,0xdb000000db,0x242424db242424db,0x41040000040000000000040,0x0,0x41040000040000000000040⟩
def w5 : W := ⟨0x104104,0xff0000ff0000,0x4141414141414141,0xbe0000be0000,0x4141be4141be4141,0x1041001000000000001,0x0,0x1041001000000000001⟩
def w6 : W := ⟨0x410410,0xffff000000000000,0xa0a0a0a0a0a0a0a,0xf5f5000000000000,0xf5f50a0a0a0a0a0a,0x40000040000,0x0,0x40000040000⟩
def w7 : W := ⟨0x820820,0xff00ff00,0x9090909090909090,0x6f006f00,0x909090906f906f90,0x0,0x0,0x0⟩
def r0 : St := ⟨0,0x8618618618a28a1861862820,[w0,w1,w2,w4,w5,w6]⟩
def r1 : St := ⟨0,0x8618a1862861861862861820,[w0,w1,w3,w4,w5,w6]⟩
def r2 : St := ⟨0,0x8628618a18618618a1861820,[w0,w2,w3,w4,w5,w6]⟩
def r3 : St := ⟨0,0x8a1862861861862861861820,[w1,w2,w3,w4,w5,w6]⟩
def r4 : St := ⟨0,0x861861861861861861861820,[w0,w1,w2,w3,w4,w5,w6]⟩
def r5 : St := ⟨0,0x8618618618a28e18618a2820,[w0,w1,w2,w4,w5,w7]⟩
def r6 : St := ⟨0,0x8618a18628618a18628a1820,[w0,w1,w3,w4,w5,w7]⟩
def r7 : St := ⟨0,0x8628618a18618a18a18a1820,[w0,w2,w3,w4,w5,w7]⟩
def r8 : St := ⟨0,0x8a18628618618a28618a1820,[w1,w2,w3,w4,w5,w7]⟩
def r9 : St := ⟨0,0x8618618618618a18618a1820,[w0,w1,w2,w3,w4,w5,w7]⟩
def r10 : St := ⟨0,0x8618628a28a38a1861862821,[w0,w1,w2,w4,w6,w7]⟩
def r11 : St := ⟨0,0x8618a28a3862861862861821,[w0,w1,w3,w4,w6,w7]⟩
def r12 : St := ⟨0,0x8628628e28628618a1861821,[w0,w2,w3,w4,w6,w7]⟩
def r13 : St := ⟨0,0x8a18638a2862862861861821,[w1,w2,w3,w4,w6,w7]⟩
def r14 : St := ⟨0,0x8618628a2862861861861821,[w0,w1,w2,w3,w4,w6,w7]⟩
def r15 : St := ⟨0,0x8a28a18618e28a1861862860,[w0,w1,w2,w5,w6,w7]⟩
def r16 : St := ⟨0,0x8a28e18628a1861862861860,[w0,w1,w3,w5,w6,w7]⟩
def r17 : St := ⟨0,0x8a38a18a18a18618a1861860,[w0,w2,w3,w5,w6,w7]⟩
def r18 : St := ⟨0,0x8e28a28618a1862861861860,[w1,w2,w3,w5,w6,w7]⟩
def r19 : St := ⟨0,0x8a28a18618a1861861861860,[w0,w1,w2,w3,w5,w6,w7]⟩
def r20 : St := ⟨0,0x8618618618a28a1861862820,[w0,w1,w2,w4,w5,w6,w7]⟩
def r21 : St := ⟨0,0x8618a1862861861862861820,[w0,w1,w3,w4,w5,w6,w7]⟩
def r22 : St := ⟨0,0x8628618a18618618a1861820,[w0,w2,w3,w4,w5,w6,w7]⟩
def r23 : St := ⟨0,0x8a1862861861862861861820,[w1,w2,w3,w4,w5,w6,w7]⟩
def r24 : St := ⟨0,0x861861861861861861861820,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24] := by rfl
def B12 := kidsLB 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r12
def fB12 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U12 := kidsLU 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r12
def fU12 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B13 := kidsLB 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r13
def fB13 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U13 := kidsLU 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r13
def fU13 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B14 := kidsLB 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r14
def fB14 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U14 := kidsLU 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r14
def fU14 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B17 := kidsLB 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r17
def fB17 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U17 := kidsLU 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r17
def fU17 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B18 := kidsLB 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r18
def fB18 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U18 := kidsLU 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r18
def fU18 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B19 := kidsLB 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r19
def fB19 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U19 := kidsLU 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r19
def fU19 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B24 := kidsLB 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r24
def fB24 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U24 := kidsLU 14114165 0xffffffffffffffff 0x820820820820820820820820 8 r24
def fU24 (s : St) := !noptF 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h5 : job.reject r5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h6 : job.reject r6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h7 : job.reject r7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h8 : job.reject r8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h9 : job.reject r9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h10 : job.reject r10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h11 : job.reject r11 = true := by decide +kernel
theorem cB12_0 : sliceOK B12 fB12 0 10 := by decide +kernel
theorem cB12_10 : sliceOK B12 fB12 10 10 := by decide +kernel
theorem cB12_20 : sliceOK B12 fB12 20 10 := by decide +kernel
theorem hB12 : B12.all fB12 = true := by
  change (B12.drop 0).all fB12 = true
  apply joinSlice cB12_0
  apply joinSlice cB12_10
  apply joinSlice cB12_20
  exact endSlices (by decide +kernel)
theorem cU12_0 : sliceOK U12 fU12 0 3 := by decide +kernel
theorem cU12_3 : sliceOK U12 fU12 3 3 := by decide +kernel
theorem hU12 : U12.all fU12 = true := by
  change (U12.drop 0).all fU12 = true
  apply joinSlice cU12_0
  apply joinSlice cU12_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h12 : job.reject r12 = true := by
  have e := expand_refute 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 6 1 [r12] (by decide +kernel) (by simpa [B12,fB12] using hB12) (by simpa [U12,fU12] using hU12)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB13_0 : sliceOK B13 fB13 0 10 := by decide +kernel
theorem cB13_10 : sliceOK B13 fB13 10 10 := by decide +kernel
theorem cB13_20 : sliceOK B13 fB13 20 10 := by decide +kernel
theorem hB13 : B13.all fB13 = true := by
  change (B13.drop 0).all fB13 = true
  apply joinSlice cB13_0
  apply joinSlice cB13_10
  apply joinSlice cB13_20
  exact endSlices (by decide +kernel)
theorem cU13_0 : sliceOK U13 fU13 0 3 := by decide +kernel
theorem cU13_3 : sliceOK U13 fU13 3 3 := by decide +kernel
theorem hU13 : U13.all fU13 = true := by
  change (U13.drop 0).all fU13 = true
  apply joinSlice cU13_0
  apply joinSlice cU13_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h13 : job.reject r13 = true := by
  have e := expand_refute 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 6 1 [r13] (by decide +kernel) (by simpa [B13,fB13] using hB13) (by simpa [U13,fU13] using hU13)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB14_0 : sliceOK B14 fB14 0 10 := by decide +kernel
theorem cB14_10 : sliceOK B14 fB14 10 10 := by decide +kernel
theorem cB14_20 : sliceOK B14 fB14 20 10 := by decide +kernel
theorem cB14_30 : sliceOK B14 fB14 30 10 := by decide +kernel
theorem hB14 : B14.all fB14 = true := by
  change (B14.drop 0).all fB14 = true
  apply joinSlice cB14_0
  apply joinSlice cB14_10
  apply joinSlice cB14_20
  apply joinSlice cB14_30
  exact endSlices (by decide +kernel)
theorem cU14_0 : sliceOK U14 fU14 0 3 := by decide +kernel
theorem cU14_3 : sliceOK U14 fU14 3 3 := by decide +kernel
theorem hU14 : U14.all fU14 = true := by
  change (U14.drop 0).all fU14 = true
  apply joinSlice cU14_0
  apply joinSlice cU14_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h14 : job.reject r14 = true := by
  have e := expand_refute 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 6 1 [r14] (by decide +kernel) (by simpa [B14,fB14] using hB14) (by simpa [U14,fU14] using hU14)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h15 : job.reject r15 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h16 : job.reject r16 = true := by decide +kernel
theorem cB17_0 : sliceOK B17 fB17 0 10 := by decide +kernel
theorem cB17_10 : sliceOK B17 fB17 10 10 := by decide +kernel
theorem cB17_20 : sliceOK B17 fB17 20 10 := by decide +kernel
theorem hB17 : B17.all fB17 = true := by
  change (B17.drop 0).all fB17 = true
  apply joinSlice cB17_0
  apply joinSlice cB17_10
  apply joinSlice cB17_20
  exact endSlices (by decide +kernel)
theorem cU17_0 : sliceOK U17 fU17 0 3 := by decide +kernel
theorem cU17_3 : sliceOK U17 fU17 3 3 := by decide +kernel
theorem hU17 : U17.all fU17 = true := by
  change (U17.drop 0).all fU17 = true
  apply joinSlice cU17_0
  apply joinSlice cU17_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h17 : job.reject r17 = true := by
  have e := expand_refute 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 6 1 [r17] (by decide +kernel) (by simpa [B17,fB17] using hB17) (by simpa [U17,fU17] using hU17)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB18_0 : sliceOK B18 fB18 0 10 := by decide +kernel
theorem cB18_10 : sliceOK B18 fB18 10 10 := by decide +kernel
theorem cB18_20 : sliceOK B18 fB18 20 10 := by decide +kernel
theorem hB18 : B18.all fB18 = true := by
  change (B18.drop 0).all fB18 = true
  apply joinSlice cB18_0
  apply joinSlice cB18_10
  apply joinSlice cB18_20
  exact endSlices (by decide +kernel)
theorem cU18_0 : sliceOK U18 fU18 0 3 := by decide +kernel
theorem cU18_3 : sliceOK U18 fU18 3 3 := by decide +kernel
theorem hU18 : U18.all fU18 = true := by
  change (U18.drop 0).all fU18 = true
  apply joinSlice cU18_0
  apply joinSlice cU18_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h18 : job.reject r18 = true := by
  have e := expand_refute 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 6 1 [r18] (by decide +kernel) (by simpa [B18,fB18] using hB18) (by simpa [U18,fU18] using hU18)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB19_0 : sliceOK B19 fB19 0 10 := by decide +kernel
theorem cB19_10 : sliceOK B19 fB19 10 10 := by decide +kernel
theorem cB19_20 : sliceOK B19 fB19 20 10 := by decide +kernel
theorem cB19_30 : sliceOK B19 fB19 30 10 := by decide +kernel
theorem hB19 : B19.all fB19 = true := by
  change (B19.drop 0).all fB19 = true
  apply joinSlice cB19_0
  apply joinSlice cB19_10
  apply joinSlice cB19_20
  apply joinSlice cB19_30
  exact endSlices (by decide +kernel)
theorem cU19_0 : sliceOK U19 fU19 0 3 := by decide +kernel
theorem cU19_3 : sliceOK U19 fU19 3 3 := by decide +kernel
theorem hU19 : U19.all fU19 = true := by
  change (U19.drop 0).all fU19 = true
  apply joinSlice cU19_0
  apply joinSlice cU19_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h19 : job.reject r19 = true := by
  have e := expand_refute 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 6 1 [r19] (by decide +kernel) (by simpa [B19,fB19] using hB19) (by simpa [U19,fU19] using hU19)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h20 : job.reject r20 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h21 : job.reject r21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h22 : job.reject r22 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h23 : job.reject r23 = true := by decide +kernel
theorem cB24_0 : sliceOK B24 fB24 0 10 := by decide +kernel
theorem cB24_10 : sliceOK B24 fB24 10 10 := by decide +kernel
theorem cB24_20 : sliceOK B24 fB24 20 10 := by decide +kernel
theorem cB24_30 : sliceOK B24 fB24 30 10 := by decide +kernel
theorem cB24_40 : sliceOK B24 fB24 40 10 := by decide +kernel
theorem cB24_50 : sliceOK B24 fB24 50 10 := by decide +kernel
theorem cB24_60 : sliceOK B24 fB24 60 10 := by decide +kernel
theorem hB24 : B24.all fB24 = true := by
  change (B24.drop 0).all fB24 = true
  apply joinSlice cB24_0
  apply joinSlice cB24_10
  apply joinSlice cB24_20
  apply joinSlice cB24_30
  apply joinSlice cB24_40
  apply joinSlice cB24_50
  apply joinSlice cB24_60
  exact endSlices (by decide +kernel)
theorem cU24_0 : sliceOK U24 fU24 0 3 := by decide +kernel
theorem cU24_3 : sliceOK U24 fU24 3 3 := by decide +kernel
theorem cU24_6 : sliceOK U24 fU24 6 3 := by decide +kernel
theorem hU24 : U24.all fU24 = true := by
  change (U24.drop 0).all fU24 = true
  apply joinSlice cU24_0
  apply joinSlice cU24_3
  apply joinSlice cU24_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h24 : job.reject r24 = true := by
  have e := expand_refute 14114165 4282657 9831508 0xffffffffffffffff 0x820820820820820820820820 6 1 [r24] (by decide +kernel) (by simpa [B24,fB24] using hB24) (by simpa [U24,fU24] using hU24)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24]
set_option maxRecDepth 100000 in
theorem done : SubRefute 14114165 9 1 := job.cert (by decide +kernel) (ball_cons subG13048945k7 (ball_cons via13847860 (ball_cons via220533 (ball_cons via9853285 (ball_cons subG13897077k6 (ball_cons subG14110773k6 (ball_cons via14114112 (ball_cons via153957 (ball_cons via203889 (ball_cons via216372 (ball_cons via12848241 (ball_cons via13045809 (ball_cons via13048896 (ball_cons via13634868 (ball_cons via13844532 (ball_cons via13847808 ball_nil)))))))))))))))) clear
end K14114165x9
theorem subG14114165k9 : SubRefute 14114165 9 1 := K14114165x9.done
namespace K956538489x8
theorem via939757056 : SubRefute 0x38038e00 5 1 := Sym.reuse [(27,21),(28,18),(29,23),(16,12),(10,6)] (by decide +kernel) subG10918464k5
theorem via939753528 : SubRefute 0x38038038 5 1 := Sym.reuse [(27,21),(28,18),(29,23),(16,12),(3,9),(4,6),(5,11)] (by decide +kernel) subG10918464k5
theorem via688036416 : SubRefute 0x29029a40 5 1 := Sym.reuse [(27,21),(24,18),(29,23)] (by decide +kernel) subG10918464k5
theorem via419532825 : SubRefute 0x19019019 5 1 := Sym.reuse [(27,9),(24,6),(28,10)] (by decide +kernel) subG104025k5
theorem via956538432 : SubRefute 0x39039e40 6 1 := Sym.reuse [(24,26),(9,3),(11,5),(6,2),(10,4),(12,14)] (by decide +kernel) subG1006878780k6
theorem via822287473 : SubRefute 0x31031c71 6 1 := Sym.reuse [(16,21),(4,18),(10,20),(28,19),(12,3),(6,2),(24,1),(17,15),(5,12),(11,14),(29,13)] (by decide +kernel) subG3993615k6
theorem via688036457 : SubRefute 0x29029a69 6 1 := Sym.reuse [(29,23),(24,18),(27,21)] (by decide +kernel) subG10918505k6
def job : Job := ⟨0x39039e79,0x8011a29,0x31028450,0xffffffffffffffff,0x20820820820820,0x228a28a2861861,0x8,[(237177,7),(0x29029a69,7),(0x31031c71,7),(0x39039e40,7),(104025,6),(0x19019019,6),(0x29029a40,6),(0x38038038,6),(0x38038e00,6)]⟩
def w0 : W := ⟨0x39,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0x1001000040000,0x0,0x1001000040000⟩
def w1 : W := ⟨0xe40,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0x40040000000,0x0,0x40040000000⟩
def w2 : W := ⟨0x39000,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0x0,0x0,0x0⟩
def w3 : W := ⟨0x39000000,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0x1000001,0x0,0x1000001⟩
def w4 : W := ⟨0x1001041,0xff00000000ff,0x2222222222222222,0xdd00000000dd,0x2222dd22222222dd,0x1040000000000,0x0,0x1040000000000⟩
def w5 : W := ⟨0x8008208,0xff000000ff00ff00,0x808080808080808,0xf7000000f700f700,0xf7080808f708f708,0x1000,0x0,0x1000⟩
def w6 : W := ⟨0x10010410,0xff000000000000,0x4545454545454545,0xba000000000000,0x45ba454545454545,0x1000000040,0x0,0x1000000040⟩
def w7 : W := ⟨0x20020820,0xff00ff0000,0x9090909090909090,0x6f006f0000,0x9090906f906f9090,0x41000000,0x0,0x41000000⟩
def r0 : St := ⟨0,0x20820862820821,[w0,w1,w2,w4,w5,w6]⟩
def r1 : St := ⟨0,0x20820861820820,[w0,w1,w3,w4,w5,w6]⟩
def r2 : St := ⟨0,0x208608a1820820,[w0,w2,w3,w4,w5,w6]⟩
def r3 : St := ⟨0,0x21821861860820,[w1,w2,w3,w4,w5,w6]⟩
def r4 : St := ⟨0,0x20820861820820,[w0,w1,w2,w3,w4,w5,w6]⟩
def r5 : St := ⟨0,0x20821821820861,[w0,w1,w2,w4,w5,w7]⟩
def r6 : St := ⟨0,0x20821820820860,[w0,w1,w3,w4,w5,w7]⟩
def r7 : St := ⟨0,0x20861860820860,[w0,w2,w3,w4,w5,w7]⟩
def r8 : St := ⟨0,0x21822820860860,[w1,w2,w3,w4,w5,w7]⟩
def r9 : St := ⟨0,0x20821820820860,[w0,w1,w2,w3,w4,w5,w7]⟩
def r10 : St := ⟨0,0x20820821821821,[w0,w1,w2,w4,w6,w7]⟩
def r11 : St := ⟨0,0x20820820821820,[w0,w1,w3,w4,w6,w7]⟩
def r12 : St := ⟨0,0x20860860821820,[w0,w2,w3,w4,w6,w7]⟩
def r13 : St := ⟨0,0x21821820861820,[w1,w2,w3,w4,w6,w7]⟩
def r14 : St := ⟨0,0x20820820821820,[w0,w1,w2,w3,w4,w6,w7]⟩
def r15 : St := ⟨0,0x21860821820821,[w0,w1,w2,w5,w6,w7]⟩
def r16 : St := ⟨0,0x21860820820820,[w0,w1,w3,w5,w6,w7]⟩
def r17 : St := ⟨0,0x218a0860820820,[w0,w2,w3,w5,w6,w7]⟩
def r18 : St := ⟨0,0x22861820860820,[w1,w2,w3,w5,w6,w7]⟩
def r19 : St := ⟨0,0x21860820820820,[w0,w1,w2,w3,w5,w6,w7]⟩
def r20 : St := ⟨0,0x20820821820821,[w0,w1,w2,w4,w5,w6,w7]⟩
def r21 : St := ⟨0,0x20820820820820,[w0,w1,w3,w4,w5,w6,w7]⟩
def r22 : St := ⟨0,0x20860860820820,[w0,w2,w3,w4,w5,w6,w7]⟩
def r23 : St := ⟨0,0x21821820860820,[w1,w2,w3,w4,w5,w6,w7]⟩
def r24 : St := ⟨0,0x20820820820820,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24] := by rfl
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h5 : job.reject r5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h6 : job.reject r6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h7 : job.reject r7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h8 : job.reject r8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h9 : job.reject r9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h10 : job.reject r10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h11 : job.reject r11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h12 : job.reject r12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h13 : job.reject r13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h14 : job.reject r14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h15 : job.reject r15 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h16 : job.reject r16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h17 : job.reject r17 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h18 : job.reject r18 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h19 : job.reject r19 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h20 : job.reject r20 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h21 : job.reject r21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h22 : job.reject r22 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h23 : job.reject r23 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h24 : job.reject r24 = true := by decide +kernel
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24]
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x39039e79 8 1 := job.cert (by decide +kernel) (ball_cons subG237177k6 (ball_cons via688036457 (ball_cons via822287473 (ball_cons via956538432 (ball_cons subG104025k5 (ball_cons via419532825 (ball_cons via688036416 (ball_cons via939753528 (ball_cons via939757056 ball_nil))))))))) clear
end K956538489x8
theorem subG956538489k8 : SubRefute 0x39039e79 8 1 := K956538489x8.done
namespace K24702185495x6
theorem via22554169365 : SubRefute 0x540555015 5 1 := Sym.reuse [(14,21),(32,23),(2,18),(12,3),(30,5),(16,9),(34,11),(4,6),(22,8)] (by decide +kernel) subG11799405k5
theorem via6123543 : SubRefute 6123543 5 1 := Sym.reuse [(4,2),(18,6),(22,8),(20,10),(19,7),(16,14)] (by decide +kernel) subG95703k5
def job : Job := ⟨0x5c05d7017,0x440415001,0x1801c2016,0x7fffffffffffffff,0x820,0x820,0x6,[(6123543,6),(0x540555015,6)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x5c05d7017 6 1 := job.cert (by decide +kernel) (ball_cons via6123543 (ball_cons via22554169365 ball_nil)) clear
end K24702185495x6
theorem subG24702185495k6 : SubRefute 0x5c05d7017 6 1 := K24702185495x6.done
namespace K15445690x7
theorem via15441978 : SubRefute 15441978 6 1 := Sym.reuse [(16,21),(15,18),(17,20),(13,19),(22,3),(16,0),(23,2),(13,1),(4,15),(22,12),(5,14)] (by decide +kernel) subG3993615k6
theorem via14913080 : SubRefute 14913080 6 1 := Sym.reuse [(5,9),(23,6),(17,10),(21,0),(15,4),(22,12)] (by decide +kernel) subG237177k6
def job : Job := ⟨0xebaeba,0x610a28,0x8aa492,0x7fffffffffffffff,0x820,0x820,0x7,[(14913080,7),(15441978,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 15445690 7 1 := job.cert (by decide +kernel) (ball_cons via14913080 (ball_cons via15441978 ball_nil)) clear
end K15445690x7
theorem subG15445690k7 : SubRefute 15445690 7 1 := K15445690x7.done
namespace K3994575x7
def job : Job := ⟨0x3cf3cf,0x205309,0x1ca0c6,0x7fffffffffffffff,0x20,0x20,0x7,[(62415,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 3994575 7 1 := job.cert (by decide +kernel) (ball_cons subG62415k6 ball_nil) clear
end K3994575x7
theorem subG3994575k7 : SubRefute 3994575 7 1 := K3994575x7.done
namespace K48330181485x7
theorem via39738149221 : SubRefute 0x940940965 6 1 := Sym.reuse [(8,21),(2,18),(32,20),(32,19),(11,3),(5,0),(35,2),(23,1),(6,15),(5,12),(30,14),(35,13)] (by decide +kernel) subG3993615k6
theorem via13962052429 : SubRefute 0x34034034d 6 1 := Sym.reuse [(8,22),(2,18),(32,23),(6,4),(30,5),(9,16),(3,12),(33,17),(21,14)] (by decide +kernel) subG14110773k6
def job : Job := ⟨0xb40b40b6d,0x40200b29,0xb00940044,0xffffffffffffffff,0x820,0x820,0x7,[(0x34034034d,7),(0x940940965,7)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0xb40b40b6d 7 1 := job.cert (by decide +kernel) (ball_cons via13962052429 (ball_cons via39738149221 ball_nil)) clear
end K48330181485x7
theorem subG48330181485k7 : SubRefute 0xb40b40b6d 7 1 := K48330181485x7.done
namespace K11983725x8
theorem via11714604 : SubRefute 11714604 5 1 := Sym.reuse [(20,18),(14,12),(3,9),(2,6),(5,11)] (by decide +kernel) subG10918464k5
theorem via3461952 : SubRefute 3461952 5 1 := Sym.reuse [(21,9),(20,6),(18,10),(21,3),(8,0),(20,4),(14,12),(14,16)] (by decide +kernel) subG104025k5
theorem via3461133 : SubRefute 3461133 5 1 := Sym.reuse [(21,9),(18,6),(20,10),(2,4),(14,16)] (by decide +kernel) subG104025k5
theorem via153957 : SubRefute 153957 5 1 := Sym.reuse [(17,15),(5,3),(11,9)] (by decide +kernel) subG54093k5
theorem via11717420 : SubRefute 11717420 6 1 := Sym.reuse [(11,5),(8,0),(2,6),(14,12),(20,18),(9,3)] (by decide +kernel) subG10918505k6
theorem via9853285 : SubRefute 9853285 6 1 := Sym.reuse [(5,12),(11,14),(17,15),(23,13),(6,2),(5,3),(18,1),(11,9),(20,7)] (by decide +kernel) subG62415k6
def job : Job := ⟨0xb6db6d,0x205b29,0x968044,0x7fffffffffffffff,0x20820820820820,0x228a28a28a1861,0x8,[(9853285,7),(10918505,7),(11717420,7),(54093,6),(153957,6),(3461133,6),(3461952,6),(10918464,6),(11714604,6)]⟩
def w0 : W := ⟨0x2d,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0x41000000000,0x0,0x41000000000⟩
def w1 : W := ⟨0xb40,0x3ffffe00000,0x204081020408102,0x3efdfa00000,0x2040befdfa08102,0x1000040000000,0x0,0x1000040000000⟩
def w2 : W := ⟨0x2d000,0xfffc0000000000,0xc183060c183060c,0xe7cc0000000000,0xce7cc60c183060c,0x0,0x0,0x0⟩
def w3 : W := ⟨0xb40000,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0x1040000,0x0,0x1040000⟩
def w4 : W := ⟨0x41041,0x1fc000000007f,0x1224489122448912,0x1b4000000006d,0x1225b4912244896d,0x1000000001000,0x0,0x1000000001000⟩
def w5 : W := ⟨0x104104,0xfe00000fe00000,0x2142850a142850a1,0xbc00000bc00000,0x21bc850a1bc850a1,0x40000000040,0x0,0x40000000040⟩
def w6 : W := ⟨0x208208,0x7f000007f0003f80,0x408102040810204,0x7b000007b0003d80,0x7b081027b0813d84,0x1000001,0x0,0x1000001⟩
def w7 : W := ⟨0x820820,0x3f8001fc000,0x4891224489122448,0x1b8000dc000,0x489121bc890de448,0x1040040000,0x0,0x1040040000⟩
def r0 : St := ⟨0,0x208218618a0820,[w0,w1,w2,w4,w5,w6]⟩
def r1 : St := ⟨0,0x20821860860820,[w0,w1,w3,w4,w5,w6]⟩
def r2 : St := ⟨0,0x218218a0860820,[w0,w2,w3,w4,w5,w6]⟩
def r3 : St := ⟨0,0x20862860860820,[w1,w2,w3,w4,w5,w6]⟩
def r4 : St := ⟨0,0x20821860860820,[w0,w1,w2,w3,w4,w5,w6]⟩
def r5 : St := ⟨0,0x20820822860821,[w0,w1,w2,w4,w5,w7]⟩
def r6 : St := ⟨0,0x20820821820821,[w0,w1,w3,w4,w5,w7]⟩
def r7 : St := ⟨0,0x21820861820821,[w0,w2,w3,w4,w5,w7]⟩
def r8 : St := ⟨0,0x20861821820821,[w1,w2,w3,w4,w5,w7]⟩
def r9 : St := ⟨0,0x20820821820821,[w0,w1,w2,w3,w4,w5,w7]⟩
def r10 : St := ⟨0,0x20860821860860,[w0,w1,w2,w4,w6,w7]⟩
def r11 : St := ⟨0,0x20860820820860,[w0,w1,w3,w4,w6,w7]⟩
def r12 : St := ⟨0,0x21860860820860,[w0,w2,w3,w4,w6,w7]⟩
def r13 : St := ⟨0,0x208a1820820860,[w1,w2,w3,w4,w6,w7]⟩
def r14 : St := ⟨0,0x20860820820860,[w0,w1,w2,w3,w4,w6,w7]⟩
def r15 : St := ⟨0,0x21820821861820,[w0,w1,w2,w5,w6,w7]⟩
def r16 : St := ⟨0,0x21820820821820,[w0,w1,w3,w5,w6,w7]⟩
def r17 : St := ⟨0,0x22820860821820,[w0,w2,w3,w5,w6,w7]⟩
def r18 : St := ⟨0,0x21861820821820,[w1,w2,w3,w5,w6,w7]⟩
def r19 : St := ⟨0,0x21820820821820,[w0,w1,w2,w3,w5,w6,w7]⟩
def r20 : St := ⟨0,0x20820821860820,[w0,w1,w2,w4,w5,w6,w7]⟩
def r21 : St := ⟨0,0x20820820820820,[w0,w1,w3,w4,w5,w6,w7]⟩
def r22 : St := ⟨0,0x21820860820820,[w0,w2,w3,w4,w5,w6,w7]⟩
def r23 : St := ⟨0,0x20861820820820,[w1,w2,w3,w4,w5,w6,w7]⟩
def r24 : St := ⟨0,0x20820820820820,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24] := by rfl
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h5 : job.reject r5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h6 : job.reject r6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h7 : job.reject r7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h8 : job.reject r8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h9 : job.reject r9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h10 : job.reject r10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h11 : job.reject r11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h12 : job.reject r12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h13 : job.reject r13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h14 : job.reject r14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h15 : job.reject r15 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h16 : job.reject r16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h17 : job.reject r17 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h18 : job.reject r18 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h19 : job.reject r19 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h20 : job.reject r20 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h21 : job.reject r21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h22 : job.reject r22 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h23 : job.reject r23 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h24 : job.reject r24 = true := by decide +kernel
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24]
set_option maxRecDepth 100000 in
theorem done : SubRefute 11983725 8 1 := job.cert (by decide +kernel) (ball_cons via9853285 (ball_cons subG10918505k6 (ball_cons via11717420 (ball_cons subG54093k5 (ball_cons via153957 (ball_cons via3461133 (ball_cons via3461952 (ball_cons subG10918464k5 (ball_cons via11714604 ball_nil))))))))) clear
end K11983725x8
theorem subG11983725k8 : SubRefute 11983725 8 1 := K11983725x8.done
namespace K6125015x7
theorem via5858688 : SubRefute 5858688 4 1 := Sym.reuse [(7,1),(19,7),(14,12),(8,0),(20,6),(16,14),(10,2),(22,8)] (by decide +kernel) subG29127k4
theorem via5058579 : SubRefute 5058579 4 1 := Sym.reuse [(19,7),(18,6),(16,14),(4,2),(22,8)] (by decide +kernel) subG29127k4
def job : Job := ⟨0x5d75d7,0x415101,0x1c24d6,0xfffffffffffffff,0x20820,0x228a2,0x7,[(29127,5),(5058579,5),(5858688,5)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 6125015 7 1 := job.cert (by decide +kernel) (ball_cons subG29127k4 (ball_cons via5058579 (ball_cons via5858688 ball_nil))) clear
end K6125015x7
theorem subG6125015k7 : SubRefute 6125015 7 1 := K6125015x7.done
namespace K7722845x9
theorem via7456512 : SubRefute 7456512 5 1 := Sym.reuse [(8,12),(9,14),(10,15),(9,0),(10,2),(16,3),(20,6),(21,8),(22,9)] (by decide +kernel) subG54093k5
theorem via7454748 : SubRefute 7454748 5 1 := Sym.reuse [(3,9),(4,6),(2,10),(21,3),(22,0),(20,4),(16,12),(14,16)] (by decide +kernel) subG104025k5
theorem via6657600 : SubRefute 6657600 5 1 := Sym.reuse [(10,6),(21,3),(22,0),(18,4),(16,12)] (by decide +kernel) subG104025k5
theorem via6656025 : SubRefute 6656025 5 1 := Sym.reuse [(0,12),(3,14),(4,15),(4,2),(16,3),(18,6),(21,8),(22,9)] (by decide +kernel) subG54093k5
theorem via3461952 : SubRefute 3461952 5 1 := Sym.reuse [(21,9),(20,6),(18,10),(21,3),(8,0),(20,4),(14,12),(14,16)] (by decide +kernel) subG104025k5
theorem via3461133 : SubRefute 3461133 5 1 := Sym.reuse [(21,9),(18,6),(20,10),(2,4),(14,16)] (by decide +kernel) subG104025k5
theorem via116508 : SubRefute 116508 5 1 := Sym.reuse [(3,9),(2,6),(4,10),(8,0),(14,12)] (by decide +kernel) subG104025k5
theorem via7722816 : SubRefute 7722816 6 1 := Sym.reuse [(9,3),(8,0),(10,2),(6,4),(21,9),(20,6),(22,8),(18,10),(14,12),(16,14)] (by decide +kernel) subG120669k6
theorem via7720989 : SubRefute 7720989 6 1 := Sym.reuse [(4,2),(21,9),(18,6),(22,8),(20,10),(16,14)] (by decide +kernel) subG120669k6
theorem via7456540 : SubRefute 7456540 6 1 := Sym.reuse [(14,3),(8,0),(20,2),(20,4),(16,9),(10,6),(22,8),(20,10),(16,12),(21,14),(21,16)] (by decide +kernel) subG120669k6
theorem via6657625 : SubRefute 6657625 6 1 := Sym.reuse [(12,3),(18,2),(6,4),(16,9),(22,8),(21,14)] (by decide +kernel) subG120669k6
theorem via3461965 : SubRefute 3461965 6 1 := Sym.reuse [(12,3),(6,2),(18,4),(14,9),(20,10),(21,16)] (by decide +kernel) subG120669k6
def job : Job := ⟨0x75d75d,0x615309,0x148454,0x7fffffffffffffff,0x820820820820820820820820,0x8e38e38e38e38e38a28a28a2,0x9,[(120669,7),(3461965,7),(6657625,7),(7456540,7),(7720989,7),(7722816,7),(54093,6),(104025,6),(116508,6),(3461133,6),(3461952,6),(6656025,6),(6657600,6),(7454748,6),(7456512,6),(5592405,6)]⟩
def w0 : W := ⟨0x1d,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x1001001000000040000000,0x0,0x1001001000000040000000⟩
def w1 : W := ⟨0x740,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0x40040040000001000000,0x0,0x40040040000001000000⟩
def w2 : W := ⟨0x1d000,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,0x0,0x0,0x0⟩
def w3 : W := ⟨0x740000,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x1041000000001,0x0,0x1041000000001⟩
def w4 : W := ⟨0x41041,0x7f000007f,0x2448912244891224,0x5b000005b,0x24489125b489125b,0x1040000001000000040000,0x0,0x1040000001000000040000⟩
def w5 : W := ⟨0x104104,0x3f8001fc000,0x4183060c183060c1,0x1f0000f8000,0x418305f4182fa0c1,0x1040000040000001000,0x0,0x1040000040000001000⟩
def w6 : W := ⟨0x208208,0xfe00000fe03f80,0x1020408102040810,0xde00000de03780,0x10de40810de43790,0x40000000000000000000000,0x0,0x40000000000000000000000⟩
def w7 : W := ⟨0x410410,0x7f01fc0000000000,0xa142850a142850a,0x7501d40000000000,0x7515d450a142850a,0x1040001000000040,0x0,0x1040001000000040⟩
def r0 : St := ⟨0,0x8a18618628a28a38618618a2,[w0,w1,w2,w4,w5,w6]⟩
def r1 : St := ⟨0,0x8a18618628a18628618618a1,[w0,w1,w3,w4,w5,w6]⟩
def r2 : St := ⟨0,0x8a18a18a28e18628628618a1,[w0,w2,w3,w4,w5,w6]⟩
def r3 : St := ⟨0,0x8a28628638a18628a18618a1,[w1,w2,w3,w4,w5,w6]⟩
def r4 : St := ⟨0,0x8a18618628a18628618618a1,[w0,w1,w2,w3,w4,w5,w6]⟩
def r5 : St := ⟨0,0x8e18618618628a2861861862,[w0,w1,w2,w4,w5,w7]⟩
def r6 : St := ⟨0,0x8e1861861861861861861861,[w0,w1,w3,w4,w5,w7]⟩
def r7 : St := ⟨0,0x8e18a18a18a1861862861861,[w0,w2,w3,w4,w5,w7]⟩
def r8 : St := ⟨0,0x8e28628628618618a1861861,[w1,w2,w3,w4,w5,w7]⟩
def r9 : St := ⟨0,0x8e1861861861861861861861,[w0,w1,w2,w3,w4,w5,w7]⟩
def r10 : St := ⟨0,0x8a18628a18628e2861862862,[w0,w1,w2,w4,w6,w7]⟩
def r11 : St := ⟨0,0x8a18628a18618a1861862861,[w0,w1,w3,w4,w6,w7]⟩
def r12 : St := ⟨0,0x8a18a28e18a18a1862862861,[w0,w2,w3,w4,w6,w7]⟩
def r13 : St := ⟨0,0x8a28638a28618a18a1862861,[w1,w2,w3,w4,w6,w7]⟩
def r14 : St := ⟨0,0x8a18628a18618a1861862861,[w0,w1,w2,w3,w4,w6,w7]⟩
def r15 : St := ⟨0,0x8a28a18618638a28618a1862,[w0,w1,w2,w5,w6,w7]⟩
def r16 : St := ⟨0,0x8a28a18618628618618a1861,[w0,w1,w3,w5,w6,w7]⟩
def r17 : St := ⟨0,0x8a28e18a18a28618628a1861,[w0,w2,w3,w5,w6,w7]⟩
def r18 : St := ⟨0,0x8a38a28628628618a18a1861,[w1,w2,w3,w5,w6,w7]⟩
def r19 : St := ⟨0,0x8a28a18618628618618a1861,[w0,w1,w2,w3,w5,w6,w7]⟩
def r20 : St := ⟨0,0x8a18618618628a2861861862,[w0,w1,w2,w4,w5,w6,w7]⟩
def r21 : St := ⟨0,0x8a1861861861861861861861,[w0,w1,w3,w4,w5,w6,w7]⟩
def r22 : St := ⟨0,0x8a18a18a18a1861862861861,[w0,w2,w3,w4,w5,w6,w7]⟩
def r23 : St := ⟨0,0x8a28628628618618a1861861,[w1,w2,w3,w4,w5,w6,w7]⟩
def r24 : St := ⟨0,0x8a1861861861861861861861,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24] := by rfl
def B0 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r0
def fB0 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U0 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r0
def fU0 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B2 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r2
def fB2 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U2 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r2
def fU2 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B3 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r3
def fB3 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U3 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r3
def fU3 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B4 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r4
def fB4 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U4 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r4
def fU4 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B10 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r10
def fB10 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U10 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r10
def fU10 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B12 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r12
def fB12 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U12 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r12
def fU12 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B13 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r13
def fB13 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U13 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r13
def fU13 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B14 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r14
def fB14 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U14 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r14
def fU14 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B15 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r15
def fB15 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U15 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r15
def fU15 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B17 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r17
def fB17 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U17 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r17
def fU17 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B18 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r18
def fB18 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U18 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r18
def fU18 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B19 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r19
def fB19 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U19 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r19
def fU19 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B20 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r20
def fB20 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U20 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r20
def fU20 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B22 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r22
def fB22 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U22 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r22
def fU22 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B23 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r23
def fB23 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U23 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r23
def fU23 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
def B24 := kidsLB 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r24
def fB24 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 1 s.ls s.pz s.ws
def U24 := kidsLU 7722845 0x7fffffffffffffff 0x820820820820820820820820 8 r24
def fU24 (s : St) := !noptF 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 8 0 s.ls s.pz s.ws
theorem cB0_0 : sliceOK B0 fB0 0 10 := by decide +kernel
theorem cB0_10 : sliceOK B0 fB0 10 10 := by decide +kernel
theorem cB0_20 : sliceOK B0 fB0 20 10 := by decide +kernel
theorem cB0_30 : sliceOK B0 fB0 30 10 := by decide +kernel
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply joinSlice cB0_0
  apply joinSlice cB0_10
  apply joinSlice cB0_20
  apply joinSlice cB0_30
  exact endSlices (by decide +kernel)
theorem cU0_0 : sliceOK U0 fU0 0 3 := by decide +kernel
theorem cU0_3 : sliceOK U0 fU0 3 3 := by decide +kernel
theorem cU0_6 : sliceOK U0 fU0 6 3 := by decide +kernel
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply joinSlice cU0_0
  apply joinSlice cU0_3
  apply joinSlice cU0_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r0] (by decide +kernel) (by simpa [B0,fB0] using hB0) (by simpa [U0,fU0] using hU0)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by decide +kernel
theorem cB2_0 : sliceOK B2 fB2 0 10 := by decide +kernel
theorem cB2_10 : sliceOK B2 fB2 10 10 := by decide +kernel
theorem cB2_20 : sliceOK B2 fB2 20 10 := by decide +kernel
theorem cB2_30 : sliceOK B2 fB2 30 10 := by decide +kernel
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply joinSlice cB2_0
  apply joinSlice cB2_10
  apply joinSlice cB2_20
  apply joinSlice cB2_30
  exact endSlices (by decide +kernel)
theorem cU2_0 : sliceOK U2 fU2 0 3 := by decide +kernel
theorem cU2_3 : sliceOK U2 fU2 3 3 := by decide +kernel
theorem cU2_6 : sliceOK U2 fU2 6 3 := by decide +kernel
theorem hU2 : U2.all fU2 = true := by
  change (U2.drop 0).all fU2 = true
  apply joinSlice cU2_0
  apply joinSlice cU2_3
  apply joinSlice cU2_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r2] (by decide +kernel) (by simpa [B2,fB2] using hB2) (by simpa [U2,fU2] using hU2)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB3_0 : sliceOK B3 fB3 0 10 := by decide +kernel
theorem cB3_10 : sliceOK B3 fB3 10 10 := by decide +kernel
theorem cB3_20 : sliceOK B3 fB3 20 10 := by decide +kernel
theorem cB3_30 : sliceOK B3 fB3 30 10 := by decide +kernel
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply joinSlice cB3_0
  apply joinSlice cB3_10
  apply joinSlice cB3_20
  apply joinSlice cB3_30
  exact endSlices (by decide +kernel)
theorem cU3_0 : sliceOK U3 fU3 0 3 := by decide +kernel
theorem cU3_3 : sliceOK U3 fU3 3 3 := by decide +kernel
theorem cU3_6 : sliceOK U3 fU3 6 3 := by decide +kernel
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply joinSlice cU3_0
  apply joinSlice cU3_3
  apply joinSlice cU3_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r3] (by decide +kernel) (by simpa [B3,fB3] using hB3) (by simpa [U3,fU3] using hU3)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB4_0 : sliceOK B4 fB4 0 10 := by decide +kernel
theorem cB4_10 : sliceOK B4 fB4 10 10 := by decide +kernel
theorem cB4_20 : sliceOK B4 fB4 20 10 := by decide +kernel
theorem cB4_30 : sliceOK B4 fB4 30 10 := by decide +kernel
theorem cB4_40 : sliceOK B4 fB4 40 10 := by decide +kernel
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply joinSlice cB4_0
  apply joinSlice cB4_10
  apply joinSlice cB4_20
  apply joinSlice cB4_30
  apply joinSlice cB4_40
  exact endSlices (by decide +kernel)
theorem cU4_0 : sliceOK U4 fU4 0 3 := by decide +kernel
theorem cU4_3 : sliceOK U4 fU4 3 3 := by decide +kernel
theorem cU4_6 : sliceOK U4 fU4 6 3 := by decide +kernel
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply joinSlice cU4_0
  apply joinSlice cU4_3
  apply joinSlice cU4_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r4] (by decide +kernel) (by simpa [B4,fB4] using hB4) (by simpa [U4,fU4] using hU4)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h5 : job.reject r5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h6 : job.reject r6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h7 : job.reject r7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h8 : job.reject r8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h9 : job.reject r9 = true := by decide +kernel
theorem cB10_0 : sliceOK B10 fB10 0 10 := by decide +kernel
theorem cB10_10 : sliceOK B10 fB10 10 10 := by decide +kernel
theorem cB10_20 : sliceOK B10 fB10 20 10 := by decide +kernel
theorem cB10_30 : sliceOK B10 fB10 30 10 := by decide +kernel
theorem hB10 : B10.all fB10 = true := by
  change (B10.drop 0).all fB10 = true
  apply joinSlice cB10_0
  apply joinSlice cB10_10
  apply joinSlice cB10_20
  apply joinSlice cB10_30
  exact endSlices (by decide +kernel)
theorem cU10_0 : sliceOK U10 fU10 0 3 := by decide +kernel
theorem cU10_3 : sliceOK U10 fU10 3 3 := by decide +kernel
theorem cU10_6 : sliceOK U10 fU10 6 3 := by decide +kernel
theorem hU10 : U10.all fU10 = true := by
  change (U10.drop 0).all fU10 = true
  apply joinSlice cU10_0
  apply joinSlice cU10_3
  apply joinSlice cU10_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h10 : job.reject r10 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r10] (by decide +kernel) (by simpa [B10,fB10] using hB10) (by simpa [U10,fU10] using hU10)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h11 : job.reject r11 = true := by decide +kernel
theorem cB12_0 : sliceOK B12 fB12 0 10 := by decide +kernel
theorem cB12_10 : sliceOK B12 fB12 10 10 := by decide +kernel
theorem cB12_20 : sliceOK B12 fB12 20 10 := by decide +kernel
theorem cB12_30 : sliceOK B12 fB12 30 10 := by decide +kernel
theorem hB12 : B12.all fB12 = true := by
  change (B12.drop 0).all fB12 = true
  apply joinSlice cB12_0
  apply joinSlice cB12_10
  apply joinSlice cB12_20
  apply joinSlice cB12_30
  exact endSlices (by decide +kernel)
theorem cU12_0 : sliceOK U12 fU12 0 3 := by decide +kernel
theorem cU12_3 : sliceOK U12 fU12 3 3 := by decide +kernel
theorem cU12_6 : sliceOK U12 fU12 6 3 := by decide +kernel
theorem hU12 : U12.all fU12 = true := by
  change (U12.drop 0).all fU12 = true
  apply joinSlice cU12_0
  apply joinSlice cU12_3
  apply joinSlice cU12_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h12 : job.reject r12 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r12] (by decide +kernel) (by simpa [B12,fB12] using hB12) (by simpa [U12,fU12] using hU12)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB13_0 : sliceOK B13 fB13 0 10 := by decide +kernel
theorem cB13_10 : sliceOK B13 fB13 10 10 := by decide +kernel
theorem cB13_20 : sliceOK B13 fB13 20 10 := by decide +kernel
theorem cB13_30 : sliceOK B13 fB13 30 10 := by decide +kernel
theorem hB13 : B13.all fB13 = true := by
  change (B13.drop 0).all fB13 = true
  apply joinSlice cB13_0
  apply joinSlice cB13_10
  apply joinSlice cB13_20
  apply joinSlice cB13_30
  exact endSlices (by decide +kernel)
theorem cU13_0 : sliceOK U13 fU13 0 3 := by decide +kernel
theorem cU13_3 : sliceOK U13 fU13 3 3 := by decide +kernel
theorem cU13_6 : sliceOK U13 fU13 6 3 := by decide +kernel
theorem hU13 : U13.all fU13 = true := by
  change (U13.drop 0).all fU13 = true
  apply joinSlice cU13_0
  apply joinSlice cU13_3
  apply joinSlice cU13_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h13 : job.reject r13 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r13] (by decide +kernel) (by simpa [B13,fB13] using hB13) (by simpa [U13,fU13] using hU13)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB14_0 : sliceOK B14 fB14 0 10 := by decide +kernel
theorem cB14_10 : sliceOK B14 fB14 10 10 := by decide +kernel
theorem cB14_20 : sliceOK B14 fB14 20 10 := by decide +kernel
theorem cB14_30 : sliceOK B14 fB14 30 10 := by decide +kernel
theorem cB14_40 : sliceOK B14 fB14 40 10 := by decide +kernel
theorem hB14 : B14.all fB14 = true := by
  change (B14.drop 0).all fB14 = true
  apply joinSlice cB14_0
  apply joinSlice cB14_10
  apply joinSlice cB14_20
  apply joinSlice cB14_30
  apply joinSlice cB14_40
  exact endSlices (by decide +kernel)
theorem cU14_0 : sliceOK U14 fU14 0 3 := by decide +kernel
theorem cU14_3 : sliceOK U14 fU14 3 3 := by decide +kernel
theorem cU14_6 : sliceOK U14 fU14 6 3 := by decide +kernel
theorem hU14 : U14.all fU14 = true := by
  change (U14.drop 0).all fU14 = true
  apply joinSlice cU14_0
  apply joinSlice cU14_3
  apply joinSlice cU14_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h14 : job.reject r14 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r14] (by decide +kernel) (by simpa [B14,fB14] using hB14) (by simpa [U14,fU14] using hU14)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB15_0 : sliceOK B15 fB15 0 10 := by decide +kernel
theorem cB15_10 : sliceOK B15 fB15 10 10 := by decide +kernel
theorem cB15_20 : sliceOK B15 fB15 20 10 := by decide +kernel
theorem cB15_30 : sliceOK B15 fB15 30 10 := by decide +kernel
theorem hB15 : B15.all fB15 = true := by
  change (B15.drop 0).all fB15 = true
  apply joinSlice cB15_0
  apply joinSlice cB15_10
  apply joinSlice cB15_20
  apply joinSlice cB15_30
  exact endSlices (by decide +kernel)
theorem cU15_0 : sliceOK U15 fU15 0 3 := by decide +kernel
theorem cU15_3 : sliceOK U15 fU15 3 3 := by decide +kernel
theorem cU15_6 : sliceOK U15 fU15 6 3 := by decide +kernel
theorem hU15 : U15.all fU15 = true := by
  change (U15.drop 0).all fU15 = true
  apply joinSlice cU15_0
  apply joinSlice cU15_3
  apply joinSlice cU15_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h15 : job.reject r15 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r15] (by decide +kernel) (by simpa [B15,fB15] using hB15) (by simpa [U15,fU15] using hU15)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h16 : job.reject r16 = true := by decide +kernel
theorem cB17_0 : sliceOK B17 fB17 0 10 := by decide +kernel
theorem cB17_10 : sliceOK B17 fB17 10 10 := by decide +kernel
theorem cB17_20 : sliceOK B17 fB17 20 10 := by decide +kernel
theorem cB17_30 : sliceOK B17 fB17 30 10 := by decide +kernel
theorem hB17 : B17.all fB17 = true := by
  change (B17.drop 0).all fB17 = true
  apply joinSlice cB17_0
  apply joinSlice cB17_10
  apply joinSlice cB17_20
  apply joinSlice cB17_30
  exact endSlices (by decide +kernel)
theorem cU17_0 : sliceOK U17 fU17 0 3 := by decide +kernel
theorem cU17_3 : sliceOK U17 fU17 3 3 := by decide +kernel
theorem cU17_6 : sliceOK U17 fU17 6 3 := by decide +kernel
theorem hU17 : U17.all fU17 = true := by
  change (U17.drop 0).all fU17 = true
  apply joinSlice cU17_0
  apply joinSlice cU17_3
  apply joinSlice cU17_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h17 : job.reject r17 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r17] (by decide +kernel) (by simpa [B17,fB17] using hB17) (by simpa [U17,fU17] using hU17)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB18_0 : sliceOK B18 fB18 0 10 := by decide +kernel
theorem cB18_10 : sliceOK B18 fB18 10 10 := by decide +kernel
theorem cB18_20 : sliceOK B18 fB18 20 10 := by decide +kernel
theorem cB18_30 : sliceOK B18 fB18 30 10 := by decide +kernel
theorem hB18 : B18.all fB18 = true := by
  change (B18.drop 0).all fB18 = true
  apply joinSlice cB18_0
  apply joinSlice cB18_10
  apply joinSlice cB18_20
  apply joinSlice cB18_30
  exact endSlices (by decide +kernel)
theorem cU18_0 : sliceOK U18 fU18 0 3 := by decide +kernel
theorem cU18_3 : sliceOK U18 fU18 3 3 := by decide +kernel
theorem cU18_6 : sliceOK U18 fU18 6 3 := by decide +kernel
theorem hU18 : U18.all fU18 = true := by
  change (U18.drop 0).all fU18 = true
  apply joinSlice cU18_0
  apply joinSlice cU18_3
  apply joinSlice cU18_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h18 : job.reject r18 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r18] (by decide +kernel) (by simpa [B18,fB18] using hB18) (by simpa [U18,fU18] using hU18)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB19_0 : sliceOK B19 fB19 0 10 := by decide +kernel
theorem cB19_10 : sliceOK B19 fB19 10 10 := by decide +kernel
theorem cB19_20 : sliceOK B19 fB19 20 10 := by decide +kernel
theorem cB19_30 : sliceOK B19 fB19 30 10 := by decide +kernel
theorem cB19_40 : sliceOK B19 fB19 40 10 := by decide +kernel
theorem hB19 : B19.all fB19 = true := by
  change (B19.drop 0).all fB19 = true
  apply joinSlice cB19_0
  apply joinSlice cB19_10
  apply joinSlice cB19_20
  apply joinSlice cB19_30
  apply joinSlice cB19_40
  exact endSlices (by decide +kernel)
theorem cU19_0 : sliceOK U19 fU19 0 3 := by decide +kernel
theorem cU19_3 : sliceOK U19 fU19 3 3 := by decide +kernel
theorem cU19_6 : sliceOK U19 fU19 6 3 := by decide +kernel
theorem hU19 : U19.all fU19 = true := by
  change (U19.drop 0).all fU19 = true
  apply joinSlice cU19_0
  apply joinSlice cU19_3
  apply joinSlice cU19_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h19 : job.reject r19 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r19] (by decide +kernel) (by simpa [B19,fB19] using hB19) (by simpa [U19,fU19] using hU19)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB20_0 : sliceOK B20 fB20 0 10 := by decide +kernel
theorem cB20_10 : sliceOK B20 fB20 10 10 := by decide +kernel
theorem cB20_20 : sliceOK B20 fB20 20 10 := by decide +kernel
theorem cB20_30 : sliceOK B20 fB20 30 10 := by decide +kernel
theorem cB20_40 : sliceOK B20 fB20 40 10 := by decide +kernel
theorem hB20 : B20.all fB20 = true := by
  change (B20.drop 0).all fB20 = true
  apply joinSlice cB20_0
  apply joinSlice cB20_10
  apply joinSlice cB20_20
  apply joinSlice cB20_30
  apply joinSlice cB20_40
  exact endSlices (by decide +kernel)
theorem cU20_0 : sliceOK U20 fU20 0 3 := by decide +kernel
theorem cU20_3 : sliceOK U20 fU20 3 3 := by decide +kernel
theorem cU20_6 : sliceOK U20 fU20 6 3 := by decide +kernel
theorem hU20 : U20.all fU20 = true := by
  change (U20.drop 0).all fU20 = true
  apply joinSlice cU20_0
  apply joinSlice cU20_3
  apply joinSlice cU20_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h20 : job.reject r20 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r20] (by decide +kernel) (by simpa [B20,fB20] using hB20) (by simpa [U20,fU20] using hU20)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h21 : job.reject r21 = true := by decide +kernel
theorem cB22_0 : sliceOK B22 fB22 0 10 := by decide +kernel
theorem cB22_10 : sliceOK B22 fB22 10 10 := by decide +kernel
theorem cB22_20 : sliceOK B22 fB22 20 10 := by decide +kernel
theorem cB22_30 : sliceOK B22 fB22 30 10 := by decide +kernel
theorem cB22_40 : sliceOK B22 fB22 40 10 := by decide +kernel
theorem hB22 : B22.all fB22 = true := by
  change (B22.drop 0).all fB22 = true
  apply joinSlice cB22_0
  apply joinSlice cB22_10
  apply joinSlice cB22_20
  apply joinSlice cB22_30
  apply joinSlice cB22_40
  exact endSlices (by decide +kernel)
theorem cU22_0 : sliceOK U22 fU22 0 3 := by decide +kernel
theorem cU22_3 : sliceOK U22 fU22 3 3 := by decide +kernel
theorem cU22_6 : sliceOK U22 fU22 6 3 := by decide +kernel
theorem hU22 : U22.all fU22 = true := by
  change (U22.drop 0).all fU22 = true
  apply joinSlice cU22_0
  apply joinSlice cU22_3
  apply joinSlice cU22_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h22 : job.reject r22 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r22] (by decide +kernel) (by simpa [B22,fB22] using hB22) (by simpa [U22,fU22] using hU22)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB23_0 : sliceOK B23 fB23 0 10 := by decide +kernel
theorem cB23_10 : sliceOK B23 fB23 10 10 := by decide +kernel
theorem cB23_20 : sliceOK B23 fB23 20 10 := by decide +kernel
theorem cB23_30 : sliceOK B23 fB23 30 10 := by decide +kernel
theorem cB23_40 : sliceOK B23 fB23 40 10 := by decide +kernel
theorem hB23 : B23.all fB23 = true := by
  change (B23.drop 0).all fB23 = true
  apply joinSlice cB23_0
  apply joinSlice cB23_10
  apply joinSlice cB23_20
  apply joinSlice cB23_30
  apply joinSlice cB23_40
  exact endSlices (by decide +kernel)
theorem cU23_0 : sliceOK U23 fU23 0 3 := by decide +kernel
theorem cU23_3 : sliceOK U23 fU23 3 3 := by decide +kernel
theorem cU23_6 : sliceOK U23 fU23 6 3 := by decide +kernel
theorem hU23 : U23.all fU23 = true := by
  change (U23.drop 0).all fU23 = true
  apply joinSlice cU23_0
  apply joinSlice cU23_3
  apply joinSlice cU23_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h23 : job.reject r23 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r23] (by decide +kernel) (by simpa [B23,fB23] using hB23) (by simpa [U23,fU23] using hU23)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB24_0 : sliceOK B24 fB24 0 10 := by decide +kernel
theorem cB24_10 : sliceOK B24 fB24 10 10 := by decide +kernel
theorem cB24_20 : sliceOK B24 fB24 20 10 := by decide +kernel
theorem cB24_30 : sliceOK B24 fB24 30 10 := by decide +kernel
theorem cB24_40 : sliceOK B24 fB24 40 10 := by decide +kernel
theorem cB24_50 : sliceOK B24 fB24 50 10 := by decide +kernel
theorem cB24_60 : sliceOK B24 fB24 60 10 := by decide +kernel
theorem cB24_70 : sliceOK B24 fB24 70 10 := by decide +kernel
theorem cB24_80 : sliceOK B24 fB24 80 10 := by decide +kernel
theorem hB24 : B24.all fB24 = true := by
  change (B24.drop 0).all fB24 = true
  apply joinSlice cB24_0
  apply joinSlice cB24_10
  apply joinSlice cB24_20
  apply joinSlice cB24_30
  apply joinSlice cB24_40
  apply joinSlice cB24_50
  apply joinSlice cB24_60
  apply joinSlice cB24_70
  apply joinSlice cB24_80
  exact endSlices (by decide +kernel)
theorem cU24_0 : sliceOK U24 fU24 0 3 := by decide +kernel
theorem cU24_3 : sliceOK U24 fU24 3 3 := by decide +kernel
theorem cU24_6 : sliceOK U24 fU24 6 3 := by decide +kernel
theorem cU24_9 : sliceOK U24 fU24 9 3 := by decide +kernel
theorem hU24 : U24.all fU24 = true := by
  change (U24.drop 0).all fU24 = true
  apply joinSlice cU24_0
  apply joinSlice cU24_3
  apply joinSlice cU24_6
  apply joinSlice cU24_9
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h24 : job.reject r24 = true := by
  have e := expand_refute 7722845 6378249 1344596 0x7fffffffffffffff 0x820820820820820820820820 6 1 [r24] (by decide +kernel) (by simpa [B24,fB24] using hB24) (by simpa [U24,fU24] using hU24)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24]
set_option maxRecDepth 100000 in
theorem done : SubRefute 7722845 9 1 := job.cert (by decide +kernel) (ball_cons subG120669k6 (ball_cons via3461965 (ball_cons via6657625 (ball_cons via7456540 (ball_cons via7720989 (ball_cons via7722816 (ball_cons subG54093k5 (ball_cons subG104025k5 (ball_cons via116508 (ball_cons via3461133 (ball_cons via3461952 (ball_cons via6656025 (ball_cons via6657600 (ball_cons via7454748 (ball_cons via7456512 (ball_cons subG5592405k5 ball_nil)))))))))))))))) clear
end K7722845x9
theorem subG7722845k9 : SubRefute 7722845 9 1 := K7722845x9.done
namespace K16110121935x8
theorem via13962105664 : SubRefute 0x34034d340 7 1 := Sym.reuse [(8,0),(14,12),(20,6),(32,18),(9,5),(15,17),(21,11),(33,23),(20,4),(14,16),(32,10),(30,22)] (by decide +kernel) subG13048945k7
def job : Job := ⟨0x3c03cf3cf,0x40205309,0x3801ca0c6,0xffffffffffffffffffffffff,0x20,0x20,0x8,[(0x34034d340,8)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x3c03cf3cf 8 1 := job.cert (by decide +kernel) (ball_cons via13962105664 ball_nil) clear
end K16110121935x8
theorem subG16110121935k8 : SubRefute 0x3c03cf3cf 8 1 := K16110121935x8.done
namespace K1022611260x10
theorem via954437120 : SubRefute 0x38e38e00 6 1 := Sym.reuse [(11,22),(23,18),(17,23),(29,20),(10,4),(11,0),(16,5),(28,2),(9,16),(21,12),(15,17),(27,14)] (by decide +kernel) subG14110773k6
theorem via954433592 : SubRefute 0x38e38038 6 1 := Sym.reuse [(5,22),(23,18),(17,23),(29,20),(5,0),(16,5),(28,2),(3,16),(21,12),(15,17),(27,14)] (by decide +kernel) subG14110773k6
theorem via886263040 : SubRefute 0x34d34d00 6 1 := Sym.reuse [(11,21),(17,18),(23,20),(29,19),(8,3),(14,0),(23,2),(26,1),(10,15),(16,12),(22,14),(28,13)] (by decide +kernel) subG3993615k6
theorem via872631604 : SubRefute 0x34034d34 6 1 := Sym.reuse [(16,21),(10,18),(4,20),(28,19),(14,3),(8,0),(26,1),(17,15),(11,12),(5,14),(29,13)] (by decide +kernel) subG3993615k6
theorem via738380588 : SubRefute 0x2c02cb2c 6 1 := Sym.reuse [(11,5),(29,23),(8,0),(2,6),(14,12),(26,18),(9,3),(27,21)] (by decide +kernel) subG10918505k6
theorem via477218560 : SubRefute 0x1c71c700 6 1 := Sym.reuse [(14,3),(8,0),(20,2),(26,4),(16,9),(10,6),(22,8),(28,10),(16,12),(21,14),(27,16)] (by decide +kernel) subG120669k6
theorem via15978240 : SubRefute 15978240 6 1 := Sym.reuse [(16,3),(14,0),(15,2),(17,4),(22,9),(20,6),(21,8),(23,10),(23,15),(21,12),(22,14),(11,16)] (by decide +kernel) subG120669k6
theorem via15732540 : SubRefute 15732540 6 1 := Sym.reuse [(3,5),(3,11),(4,17),(2,23),(21,0),(2,6),(22,12),(20,18),(9,3),(10,15),(8,21)] (by decide +kernel) subG10918505k6
theorem via14913080 : SubRefute 14913080 6 1 := Sym.reuse [(5,9),(23,6),(17,10),(21,0),(15,4),(22,12)] (by decide +kernel) subG237177k6
theorem via11717420 : SubRefute 11717420 6 1 := Sym.reuse [(11,5),(8,0),(2,6),(14,12),(20,18),(9,3)] (by decide +kernel) subG10918505k6
theorem via7456540 : SubRefute 7456540 6 1 := Sym.reuse [(14,3),(8,0),(20,2),(20,4),(16,9),(10,6),(22,8),(20,10),(16,12),(21,14),(21,16)] (by decide +kernel) subG120669k6
theorem via249660 : SubRefute 249660 6 1 := Sym.reuse [(3,9),(5,11),(2,6),(4,10),(8,0),(14,12)] (by decide +kernel) subG237177k6
theorem via1022611200 : SubRefute 0x3cf3cf00 7 1 := Sym.reuse [(26,24),(20,18),(14,12),(9,3),(10,4),(8,0),(11,5)] (by decide +kernel) subG971477049k7
theorem via477218588 : SubRefute 0x1c71c71c 7 1 := Sym.reuse [(14,12),(8,0),(20,6),(2,18),(26,24),(16,14),(10,2),(22,8),(4,20),(28,26),(9,3),(21,9)] (by decide +kernel) subG221565773k7
theorem via15974460 : SubRefute 15974460 7 1 := Sym.reuse [(21,0),(22,12),(23,6),(20,18),(3,5),(4,17),(3,11),(2,23),(15,4),(15,10),(14,22)] (by decide +kernel) subG13048945k7
theorem via13847860 : SubRefute 13847860 7 1 := Sym.reuse [(8,0),(14,12),(2,6),(20,18),(11,5),(10,4)] (by decide +kernel) subG13048945k7
theorem via1022607420 : SubRefute 0x3cf3c03c 8 1 := Sym.reuse [(14,12),(2,6),(20,18),(26,24),(5,11),(4,10),(3,9)] (by decide +kernel) subG971480640k8
theorem via1006882620 : SubRefute 0x3c03cf3c 8 1 := Sym.reuse [(10,4),(14,12),(8,0),(2,6),(26,24),(11,5),(9,3)] (by decide +kernel) subG956538489k8
theorem via15978300 : SubRefute 15978300 8 1 := Sym.reuse [(20,18),(3,9),(4,10),(5,11),(2,6),(14,12),(8,0)] (by decide +kernel) subG15179385k8
def job : Job := ⟨0x3cf3cf3c,0x8614b28,0x34928414,0xfffffffffffffffffffffffff,0x820820820820820820820820820820,0x8e38e38e38e38e38e38a28a28a1861,0xa,[(15978300,9),(0x3c03cf3c,9),(0x3cf3c03c,9),(13847860,8),(15974460,8),(0x1c71c71c,8),(0x38e38e38,8),(0x3cf3cf00,8),(249660,7),(7456540,7),(11717420,7),(14913080,7),(15732540,7),(15978240,7),(0x1c71c700,7),(0x2c02cb2c,7),(0x34034d34,7),(0x34d34d00,7),(0x38e38038,7),(0x38e38e00,7)]⟩
def w0 : W := ⟨0x3c,0xfffff,0xc0300c0300c0300c0300c03,0xff3fc,0xc0300c0300c0300c03ff3fc,0x40040001040000000040000000000,0x0,0x40040001040000000040000000000⟩
def w1 : W := ⟨0xf00,0x3fffffff00000,0x100401004010040100401004,0x3fbfeffb00000,0x100401004013fbfeffb01004,0x1000000000000000000001001000,0x0,0x1000000000000000000001001000⟩
def w2 : W := ⟨0x3c000,0x3ffffc000000000000,0x601806018060180601806018,0x3e7f9c000000000000,0x6018063e7f9c180601806018,0x1000000000000000000,0x0,0x1000000000000000000⟩
def w3 : W := ⟨0xf00000,0x3ffffc00000000000000000,0x1806018060180601806018060,0x39fe7c00000000000000000,0x1839fe7c60180601806018060,0x1040000000001000000000040,0x0,0x1040000000001000000000040⟩
def w4 : W := ⟨0x3c000000,0xffc0000000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc0000000000000000000000,0x1ff80e0380e0380e0380e0380,0x41041041000001040001,0x0,0x41041041000001040001⟩
def w5 : W := ⟨0x4104104,0xffc00003ff00000,0x284a1284a1284a1284a1284a1,0xd78000035e00000,0x284a1284a1d78a12875e284a1,0x41000000000040000001000000000,0x0,0x41000000000040000001000000000⟩
def w6 : W := ⟨0x8208208,0xffc00ffc0000000ffc00003ff,0x200802008020080200802008,0xfdc00fdc0000000fdc00003f7,0xfdc08fdc0802008fdc08023f7,0x41000000000000000000040000,0x0,0x41000000000000000000040000⟩
def w7 : W := ⟨0x10410410,0x3ff003ff000000000000000,0x4190641906419064190641906,0x2f9002f9000000000000000,0x41af941af9419064190641906,0x40000001000000000000000,0x0,0x40000001000000000000000⟩
def w8 : W := ⟨0x20820820,0x3ff00000ffc00,0x9425094250942509425094250,0x1af000006bc00,0x9425094250941af942506be50,0x1000000040000040000000,0x0,0x1000000040000040000000⟩
def r0 : St := ⟨0,0x8618618628a28a28e28618a1860821,[w0,w1,w2,w3,w5,w6,w7]⟩
def r1 : St := ⟨0,0x8618628a28618618a28618a0820860,[w0,w1,w2,w4,w5,w6,w7]⟩
def r2 : St := ⟨0,0x8618618628628618a18618a0820820,[w0,w1,w3,w4,w5,w6,w7]⟩
def r3 : St := ⟨0,0x8628618628618618a18618a1821820,[w0,w2,w3,w4,w5,w6,w7]⟩
def r4 : St := ⟨0,0x8a18a18638a18618a18a18a0820820,[w1,w2,w3,w4,w5,w6,w7]⟩
def r5 : St := ⟨0,0x8618618628618618a18618a0820820,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
def r6 : St := ⟨0,0x8618618a18a28a38a2861861860821,[w0,w1,w2,w3,w5,w6,w8]⟩
def r7 : St := ⟨0,0x8618628e1861862862861860820860,[w0,w1,w2,w4,w5,w6,w8]⟩
def r8 : St := ⟨0,0x8618618a1862862861861860820820,[w0,w1,w3,w4,w5,w6,w8]⟩
def r9 : St := ⟨0,0x8628618a1861862861861861821820,[w0,w2,w3,w4,w5,w6,w8]⟩
def r10 : St := ⟨0,0x8a18a18a28a18628618a1860820820,[w1,w2,w3,w4,w5,w6,w8]⟩
def r11 : St := ⟨0,0x8618618a1861862861861860820820,[w0,w1,w2,w3,w4,w5,w6,w8]⟩
def r12 : St := ⟨0,0x8618a28618a28a28a28618618a0821,[w0,w1,w2,w3,w5,w7,w8]⟩
def r13 : St := ⟨0,0x8618a38a1861861862861860860860,[w0,w1,w2,w4,w5,w7,w8]⟩
def r14 : St := ⟨0,0x8618a2861862861861861860860820,[w0,w1,w3,w4,w5,w7,w8]⟩
def r15 : St := ⟨0,0x8628a2861861861861861861861820,[w0,w2,w3,w4,w5,w7,w8]⟩
def r16 : St := ⟨0,0x8a18e28628a18618618a1860860820,[w1,w2,w3,w4,w5,w7,w8]⟩
def r17 : St := ⟨0,0x8618a2861861861861861860860820,[w0,w1,w2,w3,w4,w5,w7,w8]⟩
def r18 : St := ⟨0,0x8a28618618a28e28a2862861860821,[w0,w1,w2,w3,w6,w7,w8]⟩
def r19 : St := ⟨0,0x8a28628a18618a1862862860820860,[w0,w1,w2,w4,w6,w7,w8]⟩
def r20 : St := ⟨0,0x8a28618618628a1861862860820820,[w0,w1,w3,w4,w6,w7,w8]⟩
def r21 : St := ⟨0,0x8a38618618618a1861862861821820,[w0,w2,w3,w4,w6,w7,w8]⟩
def r22 : St := ⟨0,0x8e28a18628a18a18618a2860820820,[w1,w2,w3,w4,w6,w7,w8]⟩
def r23 : St := ⟨0,0x8a28618618618a1861862860820820,[w0,w1,w2,w3,w4,w6,w7,w8]⟩
def r24 : St := ⟨0,0x8618618618a28a28a2861861860821,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
def r25 : St := ⟨0,0x8618628a1861861862861860820860,[w0,w1,w2,w4,w5,w6,w7,w8]⟩
def r26 : St := ⟨0,0x861861861862861861861860820820,[w0,w1,w3,w4,w5,w6,w7,w8]⟩
def r27 : St := ⟨0,0x862861861861861861861861821820,[w0,w2,w3,w4,w5,w6,w7,w8]⟩
def r28 : St := ⟨0,0x8a18a18628a18618618a1860820820,[w1,w2,w3,w4,w5,w6,w7,w8]⟩
def r29 : St := ⟨0,0x861861861861861861861860820820,[w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29] := by rfl
def B0 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r0
def fB0 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U0 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r0
def fU0 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B1 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r1
def fB1 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U1 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r1
def fU1 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B3 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r3
def fB3 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U3 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r3
def fU3 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B4 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r4
def fB4 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U4 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r4
def fU4 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B5 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r5
def fB5 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U5 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r5
def fU5 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B6 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r6
def fB6 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U6 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r6
def fU6 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B7 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r7
def fB7 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U7 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r7
def fU7 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B10 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r10
def fB10 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U10 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r10
def fU10 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B12 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r12
def fB12 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U12 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r12
def fU12 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B13 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r13
def fB13 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U13 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r13
def fU13 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B15 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r15
def fB15 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U15 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r15
def fU15 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B16 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r16
def fB16 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U16 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r16
def fU16 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B17 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r17
def fB17 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U17 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r17
def fU17 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B18 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r18
def fB18 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U18 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r18
def fU18 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B19 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r19
def fB19 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U19 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r19
def fU19 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B21 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r21
def fB21 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U21 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r21
def fU21 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B22 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r22
def fB22 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U22 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r22
def fU22 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B23 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r23
def fB23 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U23 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r23
def fU23 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B24 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r24
def fB24 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U24 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r24
def fU24 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B25 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r25
def fB25 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U25 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r25
def fU25 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B27 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r27
def fB27 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U27 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r27
def fU27 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B28 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r28
def fB28 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U28 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r28
def fU28 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B29 := kidsLB 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r29
def fB29 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U29 := kidsLU 0x3cf3cf3c 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r29
def fU29 (s : St) := !noptF 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
theorem cB0_0 : sliceOK B0 fB0 0 7 := by decide +kernel
theorem cB0_7 : sliceOK B0 fB0 7 7 := by decide +kernel
theorem cB0_14 : sliceOK B0 fB0 14 7 := by decide +kernel
theorem cB0_21 : sliceOK B0 fB0 21 7 := by decide +kernel
theorem cB0_28 : sliceOK B0 fB0 28 7 := by decide +kernel
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply joinSlice cB0_0
  apply joinSlice cB0_7
  apply joinSlice cB0_14
  apply joinSlice cB0_21
  apply joinSlice cB0_28
  exact endSlices (by decide +kernel)
theorem cU0_0 : sliceOK U0 fU0 0 3 := by decide +kernel
theorem cU0_3 : sliceOK U0 fU0 3 3 := by decide +kernel
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply joinSlice cU0_0
  apply joinSlice cU0_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r0] (by decide +kernel) (by simpa [B0,fB0] using hB0) (by simpa [U0,fU0] using hU0)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB1_0 : sliceOK B1 fB1 0 9 := by decide +kernel
theorem cB1_9 : sliceOK B1 fB1 9 9 := by decide +kernel
theorem cB1_18 : sliceOK B1 fB1 18 9 := by decide +kernel
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply joinSlice cB1_0
  apply joinSlice cB1_9
  apply joinSlice cB1_18
  exact endSlices (by decide +kernel)
theorem cU1_0 : sliceOK U1 fU1 0 3 := by decide +kernel
theorem cU1_3 : sliceOK U1 fU1 3 3 := by decide +kernel
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply joinSlice cU1_0
  apply joinSlice cU1_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r1] (by decide +kernel) (by simpa [B1,fB1] using hB1) (by simpa [U1,fU1] using hU1)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by decide +kernel
theorem cB3_0 : sliceOK B3 fB3 0 10 := by decide +kernel
theorem cB3_10 : sliceOK B3 fB3 10 10 := by decide +kernel
theorem cB3_20 : sliceOK B3 fB3 20 10 := by decide +kernel
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply joinSlice cB3_0
  apply joinSlice cB3_10
  apply joinSlice cB3_20
  exact endSlices (by decide +kernel)
theorem cU3_0 : sliceOK U3 fU3 0 3 := by decide +kernel
theorem cU3_3 : sliceOK U3 fU3 3 3 := by decide +kernel
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply joinSlice cU3_0
  apply joinSlice cU3_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r3] (by decide +kernel) (by simpa [B3,fB3] using hB3) (by simpa [U3,fU3] using hU3)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB4_0 : sliceOK B4 fB4 0 8 := by decide +kernel
theorem cB4_8 : sliceOK B4 fB4 8 8 := by decide +kernel
theorem cB4_16 : sliceOK B4 fB4 16 8 := by decide +kernel
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply joinSlice cB4_0
  apply joinSlice cB4_8
  apply joinSlice cB4_16
  exact endSlices (by decide +kernel)
theorem cU4_0 : sliceOK U4 fU4 0 3 := by decide +kernel
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply joinSlice cU4_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r4] (by decide +kernel) (by simpa [B4,fB4] using hB4) (by simpa [U4,fU4] using hU4)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB5_0 : sliceOK B5 fB5 0 10 := by decide +kernel
theorem cB5_10 : sliceOK B5 fB5 10 10 := by decide +kernel
theorem cB5_20 : sliceOK B5 fB5 20 10 := by decide +kernel
theorem cB5_30 : sliceOK B5 fB5 30 10 := by decide +kernel
theorem hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply joinSlice cB5_0
  apply joinSlice cB5_10
  apply joinSlice cB5_20
  apply joinSlice cB5_30
  exact endSlices (by decide +kernel)
theorem cU5_0 : sliceOK U5 fU5 0 3 := by decide +kernel
theorem cU5_3 : sliceOK U5 fU5 3 3 := by decide +kernel
theorem hU5 : U5.all fU5 = true := by
  change (U5.drop 0).all fU5 = true
  apply joinSlice cU5_0
  apply joinSlice cU5_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h5 : job.reject r5 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r5] (by decide +kernel) (by simpa [B5,fB5] using hB5) (by simpa [U5,fU5] using hU5)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB6_0 : sliceOK B6 fB6 0 10 := by decide +kernel
theorem cB6_10 : sliceOK B6 fB6 10 10 := by decide +kernel
theorem cB6_20 : sliceOK B6 fB6 20 10 := by decide +kernel
theorem hB6 : B6.all fB6 = true := by
  change (B6.drop 0).all fB6 = true
  apply joinSlice cB6_0
  apply joinSlice cB6_10
  apply joinSlice cB6_20
  exact endSlices (by decide +kernel)
theorem cU6_0 : sliceOK U6 fU6 0 3 := by decide +kernel
theorem cU6_3 : sliceOK U6 fU6 3 3 := by decide +kernel
theorem hU6 : U6.all fU6 = true := by
  change (U6.drop 0).all fU6 = true
  apply joinSlice cU6_0
  apply joinSlice cU6_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h6 : job.reject r6 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r6] (by decide +kernel) (by simpa [B6,fB6] using hB6) (by simpa [U6,fU6] using hU6)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB7_0 : sliceOK B7 fB7 0 10 := by decide +kernel
theorem cB7_10 : sliceOK B7 fB7 10 10 := by decide +kernel
theorem cB7_20 : sliceOK B7 fB7 20 10 := by decide +kernel
theorem hB7 : B7.all fB7 = true := by
  change (B7.drop 0).all fB7 = true
  apply joinSlice cB7_0
  apply joinSlice cB7_10
  apply joinSlice cB7_20
  exact endSlices (by decide +kernel)
theorem cU7_0 : sliceOK U7 fU7 0 3 := by decide +kernel
theorem cU7_3 : sliceOK U7 fU7 3 3 := by decide +kernel
theorem hU7 : U7.all fU7 = true := by
  change (U7.drop 0).all fU7 = true
  apply joinSlice cU7_0
  apply joinSlice cU7_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h7 : job.reject r7 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r7] (by decide +kernel) (by simpa [B7,fB7] using hB7) (by simpa [U7,fU7] using hU7)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h8 : job.reject r8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h9 : job.reject r9 = true := by decide +kernel
theorem cB10_0 : sliceOK B10 fB10 0 10 := by decide +kernel
theorem cB10_10 : sliceOK B10 fB10 10 10 := by decide +kernel
theorem hB10 : B10.all fB10 = true := by
  change (B10.drop 0).all fB10 = true
  apply joinSlice cB10_0
  apply joinSlice cB10_10
  exact endSlices (by decide +kernel)
theorem cU10_0 : sliceOK U10 fU10 0 3 := by decide +kernel
theorem hU10 : U10.all fU10 = true := by
  change (U10.drop 0).all fU10 = true
  apply joinSlice cU10_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h10 : job.reject r10 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r10] (by decide +kernel) (by simpa [B10,fB10] using hB10) (by simpa [U10,fU10] using hU10)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h11 : job.reject r11 = true := by decide +kernel
theorem cB12_0 : sliceOK B12 fB12 0 10 := by decide +kernel
theorem cB12_10 : sliceOK B12 fB12 10 10 := by decide +kernel
theorem cB12_20 : sliceOK B12 fB12 20 10 := by decide +kernel
theorem hB12 : B12.all fB12 = true := by
  change (B12.drop 0).all fB12 = true
  apply joinSlice cB12_0
  apply joinSlice cB12_10
  apply joinSlice cB12_20
  exact endSlices (by decide +kernel)
theorem cU12_0 : sliceOK U12 fU12 0 3 := by decide +kernel
theorem cU12_3 : sliceOK U12 fU12 3 3 := by decide +kernel
theorem hU12 : U12.all fU12 = true := by
  change (U12.drop 0).all fU12 = true
  apply joinSlice cU12_0
  apply joinSlice cU12_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h12 : job.reject r12 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r12] (by decide +kernel) (by simpa [B12,fB12] using hB12) (by simpa [U12,fU12] using hU12)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB13_0 : sliceOK B13 fB13 0 10 := by decide +kernel
theorem cB13_10 : sliceOK B13 fB13 10 10 := by decide +kernel
theorem cB13_20 : sliceOK B13 fB13 20 10 := by decide +kernel
theorem hB13 : B13.all fB13 = true := by
  change (B13.drop 0).all fB13 = true
  apply joinSlice cB13_0
  apply joinSlice cB13_10
  apply joinSlice cB13_20
  exact endSlices (by decide +kernel)
theorem cU13_0 : sliceOK U13 fU13 0 3 := by decide +kernel
theorem cU13_3 : sliceOK U13 fU13 3 3 := by decide +kernel
theorem hU13 : U13.all fU13 = true := by
  change (U13.drop 0).all fU13 = true
  apply joinSlice cU13_0
  apply joinSlice cU13_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h13 : job.reject r13 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r13] (by decide +kernel) (by simpa [B13,fB13] using hB13) (by simpa [U13,fU13] using hU13)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h14 : job.reject r14 = true := by decide +kernel
theorem cB15_0 : sliceOK B15 fB15 0 10 := by decide +kernel
theorem cB15_10 : sliceOK B15 fB15 10 10 := by decide +kernel
theorem cB15_20 : sliceOK B15 fB15 20 10 := by decide +kernel
theorem hB15 : B15.all fB15 = true := by
  change (B15.drop 0).all fB15 = true
  apply joinSlice cB15_0
  apply joinSlice cB15_10
  apply joinSlice cB15_20
  exact endSlices (by decide +kernel)
theorem cU15_0 : sliceOK U15 fU15 0 3 := by decide +kernel
theorem cU15_3 : sliceOK U15 fU15 3 3 := by decide +kernel
theorem hU15 : U15.all fU15 = true := by
  change (U15.drop 0).all fU15 = true
  apply joinSlice cU15_0
  apply joinSlice cU15_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h15 : job.reject r15 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r15] (by decide +kernel) (by simpa [B15,fB15] using hB15) (by simpa [U15,fU15] using hU15)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB16_0 : sliceOK B16 fB16 0 10 := by decide +kernel
theorem cB16_10 : sliceOK B16 fB16 10 10 := by decide +kernel
theorem cB16_20 : sliceOK B16 fB16 20 10 := by decide +kernel
theorem hB16 : B16.all fB16 = true := by
  change (B16.drop 0).all fB16 = true
  apply joinSlice cB16_0
  apply joinSlice cB16_10
  apply joinSlice cB16_20
  exact endSlices (by decide +kernel)
theorem cU16_0 : sliceOK U16 fU16 0 3 := by decide +kernel
theorem cU16_3 : sliceOK U16 fU16 3 3 := by decide +kernel
theorem hU16 : U16.all fU16 = true := by
  change (U16.drop 0).all fU16 = true
  apply joinSlice cU16_0
  apply joinSlice cU16_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h16 : job.reject r16 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r16] (by decide +kernel) (by simpa [B16,fB16] using hB16) (by simpa [U16,fU16] using hU16)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB17_0 : sliceOK B17 fB17 0 10 := by decide +kernel
theorem cB17_10 : sliceOK B17 fB17 10 10 := by decide +kernel
theorem cB17_20 : sliceOK B17 fB17 20 10 := by decide +kernel
theorem cB17_30 : sliceOK B17 fB17 30 10 := by decide +kernel
theorem hB17 : B17.all fB17 = true := by
  change (B17.drop 0).all fB17 = true
  apply joinSlice cB17_0
  apply joinSlice cB17_10
  apply joinSlice cB17_20
  apply joinSlice cB17_30
  exact endSlices (by decide +kernel)
theorem cU17_0 : sliceOK U17 fU17 0 3 := by decide +kernel
theorem cU17_3 : sliceOK U17 fU17 3 3 := by decide +kernel
theorem hU17 : U17.all fU17 = true := by
  change (U17.drop 0).all fU17 = true
  apply joinSlice cU17_0
  apply joinSlice cU17_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h17 : job.reject r17 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r17] (by decide +kernel) (by simpa [B17,fB17] using hB17) (by simpa [U17,fU17] using hU17)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB18_0 : sliceOK B18 fB18 0 6 := by decide +kernel
theorem cB18_6 : sliceOK B18 fB18 6 6 := by decide +kernel
theorem cB18_12 : sliceOK B18 fB18 12 6 := by decide +kernel
theorem cB18_18 : sliceOK B18 fB18 18 6 := by decide +kernel
theorem cB18_24 : sliceOK B18 fB18 24 6 := by decide +kernel
theorem cB18_30 : sliceOK B18 fB18 30 6 := by decide +kernel
theorem hB18 : B18.all fB18 = true := by
  change (B18.drop 0).all fB18 = true
  apply joinSlice cB18_0
  apply joinSlice cB18_6
  apply joinSlice cB18_12
  apply joinSlice cB18_18
  apply joinSlice cB18_24
  apply joinSlice cB18_30
  exact endSlices (by decide +kernel)
theorem cU18_0 : sliceOK U18 fU18 0 3 := by decide +kernel
theorem cU18_3 : sliceOK U18 fU18 3 3 := by decide +kernel
theorem hU18 : U18.all fU18 = true := by
  change (U18.drop 0).all fU18 = true
  apply joinSlice cU18_0
  apply joinSlice cU18_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h18 : job.reject r18 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r18] (by decide +kernel) (by simpa [B18,fB18] using hB18) (by simpa [U18,fU18] using hU18)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB19_0 : sliceOK B19 fB19 0 10 := by decide +kernel
theorem cB19_10 : sliceOK B19 fB19 10 10 := by decide +kernel
theorem cB19_20 : sliceOK B19 fB19 20 10 := by decide +kernel
theorem hB19 : B19.all fB19 = true := by
  change (B19.drop 0).all fB19 = true
  apply joinSlice cB19_0
  apply joinSlice cB19_10
  apply joinSlice cB19_20
  exact endSlices (by decide +kernel)
theorem cU19_0 : sliceOK U19 fU19 0 3 := by decide +kernel
theorem cU19_3 : sliceOK U19 fU19 3 3 := by decide +kernel
theorem hU19 : U19.all fU19 = true := by
  change (U19.drop 0).all fU19 = true
  apply joinSlice cU19_0
  apply joinSlice cU19_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h19 : job.reject r19 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r19] (by decide +kernel) (by simpa [B19,fB19] using hB19) (by simpa [U19,fU19] using hU19)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h20 : job.reject r20 = true := by decide +kernel
theorem cB21_0 : sliceOK B21 fB21 0 10 := by decide +kernel
theorem cB21_10 : sliceOK B21 fB21 10 10 := by decide +kernel
theorem cB21_20 : sliceOK B21 fB21 20 10 := by decide +kernel
theorem hB21 : B21.all fB21 = true := by
  change (B21.drop 0).all fB21 = true
  apply joinSlice cB21_0
  apply joinSlice cB21_10
  apply joinSlice cB21_20
  exact endSlices (by decide +kernel)
theorem cU21_0 : sliceOK U21 fU21 0 3 := by decide +kernel
theorem cU21_3 : sliceOK U21 fU21 3 3 := by decide +kernel
theorem hU21 : U21.all fU21 = true := by
  change (U21.drop 0).all fU21 = true
  apply joinSlice cU21_0
  apply joinSlice cU21_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h21 : job.reject r21 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r21] (by decide +kernel) (by simpa [B21,fB21] using hB21) (by simpa [U21,fU21] using hU21)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB22_0 : sliceOK B22 fB22 0 10 := by decide +kernel
theorem cB22_10 : sliceOK B22 fB22 10 10 := by decide +kernel
theorem hB22 : B22.all fB22 = true := by
  change (B22.drop 0).all fB22 = true
  apply joinSlice cB22_0
  apply joinSlice cB22_10
  exact endSlices (by decide +kernel)
theorem cU22_0 : sliceOK U22 fU22 0 3 := by decide +kernel
theorem hU22 : U22.all fU22 = true := by
  change (U22.drop 0).all fU22 = true
  apply joinSlice cU22_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h22 : job.reject r22 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r22] (by decide +kernel) (by simpa [B22,fB22] using hB22) (by simpa [U22,fU22] using hU22)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB23_0 : sliceOK B23 fB23 0 10 := by decide +kernel
theorem cB23_10 : sliceOK B23 fB23 10 10 := by decide +kernel
theorem cB23_20 : sliceOK B23 fB23 20 10 := by decide +kernel
theorem cB23_30 : sliceOK B23 fB23 30 10 := by decide +kernel
theorem hB23 : B23.all fB23 = true := by
  change (B23.drop 0).all fB23 = true
  apply joinSlice cB23_0
  apply joinSlice cB23_10
  apply joinSlice cB23_20
  apply joinSlice cB23_30
  exact endSlices (by decide +kernel)
theorem cU23_0 : sliceOK U23 fU23 0 3 := by decide +kernel
theorem cU23_3 : sliceOK U23 fU23 3 3 := by decide +kernel
theorem hU23 : U23.all fU23 = true := by
  change (U23.drop 0).all fU23 = true
  apply joinSlice cU23_0
  apply joinSlice cU23_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h23 : job.reject r23 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r23] (by decide +kernel) (by simpa [B23,fB23] using hB23) (by simpa [U23,fU23] using hU23)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB24_0 : sliceOK B24 fB24 0 5 := by decide +kernel
theorem cB24_5 : sliceOK B24 fB24 5 5 := by decide +kernel
theorem cB24_10 : sliceOK B24 fB24 10 5 := by decide +kernel
theorem cB24_15 : sliceOK B24 fB24 15 5 := by decide +kernel
theorem cB24_20 : sliceOK B24 fB24 20 5 := by decide +kernel
theorem cB24_25 : sliceOK B24 fB24 25 5 := by decide +kernel
theorem cB24_30 : sliceOK B24 fB24 30 5 := by decide +kernel
theorem cB24_35 : sliceOK B24 fB24 35 5 := by decide +kernel
theorem cB24_40 : sliceOK B24 fB24 40 5 := by decide +kernel
theorem cB24_45 : sliceOK B24 fB24 45 5 := by decide +kernel
theorem cB24_50 : sliceOK B24 fB24 50 5 := by decide +kernel
theorem hB24 : B24.all fB24 = true := by
  change (B24.drop 0).all fB24 = true
  apply joinSlice cB24_0
  apply joinSlice cB24_5
  apply joinSlice cB24_10
  apply joinSlice cB24_15
  apply joinSlice cB24_20
  apply joinSlice cB24_25
  apply joinSlice cB24_30
  apply joinSlice cB24_35
  apply joinSlice cB24_40
  apply joinSlice cB24_45
  apply joinSlice cB24_50
  exact endSlices (by decide +kernel)
theorem cU24_0 : sliceOK U24 fU24 0 3 := by decide +kernel
theorem cU24_3 : sliceOK U24 fU24 3 3 := by decide +kernel
theorem cU24_6 : sliceOK U24 fU24 6 3 := by decide +kernel
theorem hU24 : U24.all fU24 = true := by
  change (U24.drop 0).all fU24 = true
  apply joinSlice cU24_0
  apply joinSlice cU24_3
  apply joinSlice cU24_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h24 : job.reject r24 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r24] (by decide +kernel) (by simpa [B24,fB24] using hB24) (by simpa [U24,fU24] using hU24)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB25_0 : sliceOK B25 fB25 0 10 := by decide +kernel
theorem cB25_10 : sliceOK B25 fB25 10 10 := by decide +kernel
theorem cB25_20 : sliceOK B25 fB25 20 10 := by decide +kernel
theorem cB25_30 : sliceOK B25 fB25 30 10 := by decide +kernel
theorem hB25 : B25.all fB25 = true := by
  change (B25.drop 0).all fB25 = true
  apply joinSlice cB25_0
  apply joinSlice cB25_10
  apply joinSlice cB25_20
  apply joinSlice cB25_30
  exact endSlices (by decide +kernel)
theorem cU25_0 : sliceOK U25 fU25 0 3 := by decide +kernel
theorem cU25_3 : sliceOK U25 fU25 3 3 := by decide +kernel
theorem hU25 : U25.all fU25 = true := by
  change (U25.drop 0).all fU25 = true
  apply joinSlice cU25_0
  apply joinSlice cU25_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h25 : job.reject r25 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r25] (by decide +kernel) (by simpa [B25,fB25] using hB25) (by simpa [U25,fU25] using hU25)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h26 : job.reject r26 = true := by decide +kernel
theorem cB27_0 : sliceOK B27 fB27 0 10 := by decide +kernel
theorem cB27_10 : sliceOK B27 fB27 10 10 := by decide +kernel
theorem cB27_20 : sliceOK B27 fB27 20 10 := by decide +kernel
theorem cB27_30 : sliceOK B27 fB27 30 10 := by decide +kernel
theorem hB27 : B27.all fB27 = true := by
  change (B27.drop 0).all fB27 = true
  apply joinSlice cB27_0
  apply joinSlice cB27_10
  apply joinSlice cB27_20
  apply joinSlice cB27_30
  exact endSlices (by decide +kernel)
theorem cU27_0 : sliceOK U27 fU27 0 3 := by decide +kernel
theorem cU27_3 : sliceOK U27 fU27 3 3 := by decide +kernel
theorem hU27 : U27.all fU27 = true := by
  change (U27.drop 0).all fU27 = true
  apply joinSlice cU27_0
  apply joinSlice cU27_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h27 : job.reject r27 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r27] (by decide +kernel) (by simpa [B27,fB27] using hB27) (by simpa [U27,fU27] using hU27)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB28_0 : sliceOK B28 fB28 0 10 := by decide +kernel
theorem cB28_10 : sliceOK B28 fB28 10 10 := by decide +kernel
theorem cB28_20 : sliceOK B28 fB28 20 10 := by decide +kernel
theorem hB28 : B28.all fB28 = true := by
  change (B28.drop 0).all fB28 = true
  apply joinSlice cB28_0
  apply joinSlice cB28_10
  apply joinSlice cB28_20
  exact endSlices (by decide +kernel)
theorem cU28_0 : sliceOK U28 fU28 0 3 := by decide +kernel
theorem cU28_3 : sliceOK U28 fU28 3 3 := by decide +kernel
theorem hU28 : U28.all fU28 = true := by
  change (U28.drop 0).all fU28 = true
  apply joinSlice cU28_0
  apply joinSlice cU28_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h28 : job.reject r28 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r28] (by decide +kernel) (by simpa [B28,fB28] using hB28) (by simpa [U28,fU28] using hU28)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB29_0 : sliceOK B29 fB29 0 8 := by decide +kernel
theorem cB29_8 : sliceOK B29 fB29 8 8 := by decide +kernel
theorem cB29_16 : sliceOK B29 fB29 16 8 := by decide +kernel
theorem cB29_24 : sliceOK B29 fB29 24 8 := by decide +kernel
theorem cB29_32 : sliceOK B29 fB29 32 8 := by decide +kernel
theorem cB29_40 : sliceOK B29 fB29 40 8 := by decide +kernel
theorem cB29_48 : sliceOK B29 fB29 48 8 := by decide +kernel
theorem cB29_56 : sliceOK B29 fB29 56 8 := by decide +kernel
theorem hB29 : B29.all fB29 = true := by
  change (B29.drop 0).all fB29 = true
  apply joinSlice cB29_0
  apply joinSlice cB29_8
  apply joinSlice cB29_16
  apply joinSlice cB29_24
  apply joinSlice cB29_32
  apply joinSlice cB29_40
  apply joinSlice cB29_48
  apply joinSlice cB29_56
  exact endSlices (by decide +kernel)
theorem cU29_0 : sliceOK U29 fU29 0 3 := by decide +kernel
theorem cU29_3 : sliceOK U29 fU29 3 3 := by decide +kernel
theorem hU29 : U29.all fU29 = true := by
  change (U29.drop 0).all fU29 = true
  apply joinSlice cU29_0
  apply joinSlice cU29_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h29 : job.reject r29 = true := by
  have e := expand_refute 0x3cf3cf3c 0x8614b28 0x34928414 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r29] (by decide +kernel) (by simpa [B29,fB29] using hB29) (by simpa [U29,fU29] using hU29)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29]
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x3cf3cf3c 10 1 := job.cert (by decide +kernel) (ball_cons via15978300 (ball_cons via1006882620 (ball_cons via1022607420 (ball_cons via13847860 (ball_cons via15974460 (ball_cons via477218588 (ball_cons subG954437176k7 (ball_cons via1022611200 (ball_cons via249660 (ball_cons via7456540 (ball_cons via11717420 (ball_cons via14913080 (ball_cons via15732540 (ball_cons via15978240 (ball_cons via477218560 (ball_cons via738380588 (ball_cons via872631604 (ball_cons via886263040 (ball_cons via954433592 (ball_cons via954437120 ball_nil)))))))))))))))))))) clear
end K1022611260x10
theorem subG1022611260k10 : SubRefute 0x3cf3cf3c 10 1 := K1022611260x10.done
namespace K33294250015x9
theorem via6123543 : SubRefute 6123543 5 1 := Sym.reuse [(4,2),(18,6),(22,8),(20,10),(19,7),(16,14)] (by decide +kernel) subG95703k5
theorem via30064885788 : SubRefute 0x70001c01c 5 1 := Sym.reuse [(34,21),(33,18),(32,23),(4,15),(3,12),(2,17),(16,9),(4,6),(14,11)] (by decide +kernel) subG10918464k5
theorem via26850099225 : SubRefute 0x640640019 5 1 := Sym.reuse [(0,12),(3,14),(4,15),(30,0),(33,2),(34,3),(18,6),(21,8),(22,9)] (by decide +kernel) subG54093k5
theorem via13962104832 : SubRefute 0x34034d000 5 1 := Sym.reuse [(30,21),(33,18),(32,23),(33,15),(30,12),(20,17),(30,9),(33,6),(14,11)] (by decide +kernel) subG10918464k5
theorem via7454748 : SubRefute 7454748 5 1 := Sym.reuse [(3,9),(4,6),(2,10),(21,3),(22,0),(20,4),(16,12),(14,16)] (by decide +kernel) subG104025k5
theorem via6656025 : SubRefute 6656025 5 1 := Sym.reuse [(0,12),(3,14),(4,15),(4,2),(16,3),(18,6),(21,8),(22,9)] (by decide +kernel) subG54093k5
theorem via3461133 : SubRefute 3461133 5 1 := Sym.reuse [(21,9),(18,6),(20,10),(2,4),(14,16)] (by decide +kernel) subG104025k5
theorem via31146233856 : SubRefute 0x74075d000 6 1 := Sym.reuse [(34,5),(30,11),(33,17),(32,23),(22,0),(18,6),(21,12),(20,18),(16,3),(21,9),(14,21)] (by decide +kernel) subG10918505k6
theorem via31146115101 : SubRefute 0x74074001d 6 1 := Sym.reuse [(0,12),(3,14),(4,15),(2,13),(30,0),(33,2),(34,3),(32,1),(18,6),(21,8),(22,9),(20,7)] (by decide +kernel) subG62415k6
theorem via31138631709 : SubRefute 0x74001d01d 6 1 := Sym.reuse [(30,5),(34,11),(33,17),(32,23),(4,6),(3,12),(2,18),(16,9),(14,21)] (by decide +kernel) subG10918505k6
theorem via30072225820 : SubRefute 0x70071c01c 6 1 := Sym.reuse [(14,22),(20,18),(2,23),(32,20),(15,4),(21,0),(3,5),(33,2),(14,12),(15,17),(34,14)] (by decide +kernel) subG14110773k6
theorem via28998107163 : SubRefute 0x6c06c001b 6 1 := Sym.reuse [(0,12),(3,14),(4,15),(1,13),(30,0),(33,2),(34,3),(31,1),(18,6),(21,8),(22,9),(19,7)] (by decide +kernel) subG62415k6
theorem via13962104845 : SubRefute 0x34034d00d 6 1 := Sym.reuse [(14,22),(2,18),(20,23),(32,20),(15,4),(3,0),(21,5),(33,2),(12,16),(3,12),(33,17),(30,14)] (by decide +kernel) subG14110773k6
theorem via7987230 : SubRefute 7987230 6 1 := Sym.reuse [(3,21),(4,18),(2,20),(1,19),(22,0),(16,12)] (by decide +kernel) subG3993615k6
theorem via7720989 : SubRefute 7720989 6 1 := Sym.reuse [(4,2),(21,9),(18,6),(22,8),(20,10),(16,14)] (by decide +kernel) subG120669k6
theorem via7188507 : SubRefute 7188507 6 1 := Sym.reuse [(0,12),(3,14),(4,15),(1,13),(4,2),(16,3),(18,6),(21,8),(22,9),(19,7)] (by decide +kernel) subG62415k6
theorem via8253471 : SubRefute 8253471 7 1 := Sym.reuse [(4,2),(21,9),(18,6),(22,8),(20,10),(19,7),(16,14)] (by decide +kernel) subG128991k7
theorem via31146233885 : SubRefute 0x74075d01d 8 1 := Sym.reuse [(14,21),(2,18),(32,23),(3,12),(33,17),(30,5),(16,9),(4,6),(22,8),(34,11)] (by decide +kernel) subG11983725k8
def job : Job := ⟨0x7c07df01f,0x440615009,0x3801ca016,0x7ffffffffffffffffffffffff,0x820820820820820820820820820820,0x8e38e38e38e28a28a28a28a28a2860,0x9,[(0x74075d01d,9),(8253471,8),(3993615,7),(7188507,7),(7720989,7),(7987230,7),(0x34034d00d,7),(0x6c06c001b,7),(0x70071c01c,7),(0x74001d01d,7),(0x74074001d,7),(0x74075d000,7),(0x5c05d7017,7),(3461133,6),(6656025,6),(7454748,6),(0x34034d000,6),(0x640640019,6),(0x70001c01c,6),(6123543,6)]⟩
def w0 : W := ⟨0x1f,0x3fffff,0x700e01c0380700e01c03807,0x3fc7f8,0x700e01c0380700e01ffc7f8,0x1000000040000000000000000,0x0,0x1000000040000000000000000⟩
def w1 : W := ⟨0x1f000,0x7fffffffc00000,0x180300600c0180300600c018,0x7e7fcff9c00000,0x180300600c7e7fcff9c0c018,0x40000000001000040000000000,0x0,0x40000000001000040000000000⟩
def w2 : W := ⟨0x7c0000,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0x1000000000000040000000000000,0x0,0x1000000000000040000000000000⟩
def w3 : W := ⟨0x7c0000000,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0x40000041040000000000041041040,0x0,0x40000041040000000000041041040⟩
def w4 : W := ⟨0x40041001,0xffe00000000001ffc007ff,0x200400801002004008010020,0xfbe00000000001f7c007df,0x20fbe08010020041f7c107df,0x1000040000000001000040000000,0x0,0x1000040000000001000040000000⟩
def w5 : W := ⟨0x80082002,0x0,0x149292524a4949292524a4949,0x0,0x149292524a4949292524a4949,0x1041041040041041001001000001,0x0,0x1041041040041041001001000001⟩
def w6 : W := ⟨0x100104004,0xffe00000000,0x282504a0941282504a0941282,0xafa00000000,0x282504a0941282afaa0941282,0x40001000000000040000040000,0x0,0x40001000000000040000040000⟩
def w7 : W := ⟨0x200208008,0x3ff800000003ff800,0x4108210420841082104208410,0x1f7800000001f7800,0x410821041f7c10821041f7c10,0x40000000001000000000000000000,0x0,0x40000000001000000000000000000⟩
def w8 : W := ⟨0x400410010,0x7ff001ffc007ff00000000000,0x40080100200400801002004,0x7fb001fec007fb00000000000,0x7fb009fec027fb00801002004,0x1000040000000001000001000,0x0,0x1000040000000001000001000⟩
def r0 : St := ⟨0,0x8a18618a28a1861861821862861860,[w0,w1,w2,w4,w6,w7,w8]⟩
def r1 : St := ⟨0,0x8628618618618618a1821821820820,[w0,w1,w3,w4,w6,w7,w8]⟩
def r2 : St := ⟨0,0x8618a1861861862861861821820820,[w0,w2,w3,w4,w6,w7,w8]⟩
def r3 : St := ⟨0,0x8618628618618a1861821821820820,[w1,w2,w3,w4,w6,w7,w8]⟩
def r4 : St := ⟨0,0x861861861861861861821821820820,[w0,w1,w2,w3,w4,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4] := by rfl
def B4 := kidsLB 0x7c07df01f 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 r4
def fB4 (s : St) := !noptF 0x7c07df01f 0x440615009 0x3801ca016 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 1 s.ls s.pz s.ws
def U4 := kidsLU 0x7c07df01f 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 r4
def fU4 (s : St) := !noptF 0x7c07df01f 0x440615009 0x3801ca016 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by decide +kernel
theorem cB4_0 : sliceOK B4 fB4 0 10 := by decide +kernel
theorem cB4_10 : sliceOK B4 fB4 10 10 := by decide +kernel
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply joinSlice cB4_0
  apply joinSlice cB4_10
  exact endSlices (by decide +kernel)
theorem cU4_0 : sliceOK U4 fU4 0 3 := by decide +kernel
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply joinSlice cU4_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by
  have e := expand_refute 0x7c07df01f 0x440615009 0x3801ca016 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 6 1 [r4] (by decide +kernel) (by simpa [B4,fB4] using hB4) (by simpa [U4,fU4] using hU4)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4]
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x7c07df01f 9 1 := job.cert (by decide +kernel) (ball_cons via31146233885 (ball_cons via8253471 (ball_cons subG3993615k6 (ball_cons via7188507 (ball_cons via7720989 (ball_cons via7987230 (ball_cons via13962104845 (ball_cons via28998107163 (ball_cons via30072225820 (ball_cons via31138631709 (ball_cons via31146115101 (ball_cons via31146233856 (ball_cons subG24702185495k6 (ball_cons via3461133 (ball_cons via6656025 (ball_cons via7454748 (ball_cons via13962104832 (ball_cons via26850099225 (ball_cons via30064885788 (ball_cons via6123543 ball_nil)))))))))))))))))))) clear
end K33294250015x9
theorem subG33294250015k9 : SubRefute 0x7c07df01f 9 1 := K33294250015x9.done
namespace K12516335x9
theorem via11448363 : SubRefute 11448363 5 1 := Sym.reuse [(12,0),(15,2),(17,4),(13,1),(18,6),(21,8),(23,10),(19,7),(3,14),(5,16)] (by decide +kernel) subG95703k5
theorem via3461952 : SubRefute 3461952 5 1 := Sym.reuse [(21,9),(20,6),(18,10),(21,3),(8,0),(20,4),(14,12),(14,16)] (by decide +kernel) subG104025k5
theorem via3461133 : SubRefute 3461133 5 1 := Sym.reuse [(21,9),(18,6),(20,10),(2,4),(14,16)] (by decide +kernel) subG104025k5
theorem via3994560 : SubRefute 3994560 6 1 := Sym.reuse [(20,18),(9,3),(8,0),(6,2),(7,1),(14,12)] (by decide +kernel) subG3993615k6
theorem via9853285 : SubRefute 9853285 6 1 := Sym.reuse [(5,12),(11,14),(17,15),(23,13),(6,2),(5,3),(18,1),(11,9),(20,7)] (by decide +kernel) subG62415k6
theorem via162279 : SubRefute 162279 6 1 := Sym.reuse [(17,15),(5,3),(11,9)] (by decide +kernel) subG62415k6
theorem via11717420 : SubRefute 11717420 6 1 := Sym.reuse [(11,5),(8,0),(2,6),(14,12),(20,18),(9,3)] (by decide +kernel) subG10918505k6
theorem via3461965 : SubRefute 3461965 6 1 := Sym.reuse [(12,3),(6,2),(18,4),(14,9),(20,10),(21,16)] (by decide +kernel) subG120669k6
theorem via11983680 : SubRefute 11983680 6 1 := Sym.reuse [(21,22),(20,18),(20,23),(15,4),(14,0),(12,5),(17,2),(9,16),(8,12),(6,17),(11,14)] (by decide +kernel) subG14110773k6
theorem via11980845 : SubRefute 11980845 6 1 := Sym.reuse [(21,22),(20,23),(15,4),(12,0),(14,5),(17,2),(3,16)] (by decide +kernel) subG14110773k6
theorem via12250030 : SubRefute 12250030 7 1 := Sym.reuse [(7,1),(11,5),(8,0),(2,6),(14,12),(20,18),(9,3)] (by decide +kernel) subG11451115k7
theorem via12516288 : SubRefute 12516288 7 1 := Sym.reuse [(20,18),(14,12),(9,3),(8,0),(6,2),(11,5),(7,1)] (by decide +kernel) subG12513327k7
def job : Job := ⟨0xbefbef,0x205b29,0x9ea0c6,0x7ffffffffffffffffffffffff,0x820820820820820820820820820820,0x8e38e38a28a28a28a28a2861861860,0x9,[(11983725,9),(3994575,8),(12513327,8),(12516288,8),(11451115,8),(12250030,8),(11980845,7),(11983680,7),(3461965,7),(10918505,7),(11717420,7),(62415,7),(162279,7),(9853285,7),(3993615,7),(3994560,7),(11799405,6),(3461133,6),(3461952,6),(11448363,6)]⟩
def w0 : W := ⟨0x2f,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0x1000040000000000040000040000,0x0,0x1000040000000000040000040000⟩
def w1 : W := ⟨0xbc0,0x3fffffffe00000000,0xc0180300600c0180300600c,0x3f9ff3fe600000000,0xc018033f9ff3fe60300600c,0x40040001000000000001000001000,0x0,0x40040001000000000001000001000⟩
def w2 : W := ⟨0x2f000,0xfffffc0000000000000000,0x700e01c0380700e01c038070,0xf1fe3c0000000000000000,0x70f1fe3c380700e01c038070,0x1000000000000000000000000,0x0,0x1000000000000000000000000⟩
def w3 : W := ⟨0xbc0000,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,0x1040000000000000000,0x0,0x1040000000000000000⟩
def w4 : W := ⟨0x41041,0x1ffc00000000000007ff,0x841082104208410821042084,0x1dec000000000000077b,0x84109dec420841082104277b,0x1000000040000000,0x0,0x1000000040000000⟩
def w5 : W := ⟨0x82082,0x0,0x1192324648c9192324648c919,0x0,0x1192324648c9192324648c919,0x1041000040001041041000000001,0x0,0x1041000040001041041000000001⟩
def w6 : W := ⟨0x104104,0xffe00000000ffe00000000,0x2024048090120240480901202,0xbfa00000000bfa00000000,0x202bfa80901202bfa80901202,0x40000000000000040000001000000,0x0,0x40000000000000040000001000000⟩
def w7 : W := ⟨0x208208,0x7ff000000007ff000003ff800,0x200400801002004008010020,0x7df000000007df000003ef800,0x7df040080107df040083ef820,0x41000000000000000000,0x0,0x41000000000000000000⟩
def w8 : W := ⟨0x820820,0x3ff800001ffc00000,0x4408811022044088110220440,0x1df800000efc00000,0x440881101dfc40880efe20440,0x1040041000040001000000000040,0x0,0x1040041000040001000000000040⟩
def r0 : St := ⟨0,0x861862820861861861861820820820,[w0,w1,w2,w4,w6,w7,w8]⟩
def r1 : St := ⟨0,0x861863820860821861861820820820,[w0,w1,w3,w4,w6,w7,w8]⟩
def r2 : St := ⟨0,0x8a18a2821860821861862820821820,[w0,w2,w3,w4,w6,w7,w8]⟩
def r3 : St := ⟨0,0x8628628608608218618a1820860820,[w1,w2,w3,w4,w6,w7,w8]⟩
def r4 : St := ⟨0,0x861862820860821861861820820820,[w0,w1,w2,w3,w4,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4] := by rfl
def B0 := kidsLB 12516335 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 r0
def fB0 (s : St) := !noptF 12516335 2120489 10395846 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 1 s.ls s.pz s.ws
def U0 := kidsLU 12516335 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 r0
def fU0 (s : St) := !noptF 12516335 2120489 10395846 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 0 s.ls s.pz s.ws
def B4 := kidsLB 12516335 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 r4
def fB4 (s : St) := !noptF 12516335 2120489 10395846 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 1 s.ls s.pz s.ws
def U4 := kidsLU 12516335 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 r4
def fU4 (s : St) := !noptF 12516335 2120489 10395846 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 8 0 s.ls s.pz s.ws
theorem cB0_0 : sliceOK B0 fB0 0 9 := by decide +kernel
theorem cB0_9 : sliceOK B0 fB0 9 9 := by decide +kernel
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply joinSlice cB0_0
  apply joinSlice cB0_9
  exact endSlices (by decide +kernel)
theorem cU0_0 : sliceOK U0 fU0 0 3 := by decide +kernel
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply joinSlice cU0_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by
  have e := expand_refute 12516335 2120489 10395846 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 6 1 [r0] (by decide +kernel) (by simpa [B0,fB0] using hB0) (by simpa [U0,fU0] using hU0)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by decide +kernel
theorem cB4_0 : sliceOK B4 fB4 0 8 := by decide +kernel
theorem cB4_8 : sliceOK B4 fB4 8 8 := by decide +kernel
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply joinSlice cB4_0
  apply joinSlice cB4_8
  exact endSlices (by decide +kernel)
theorem cU4_0 : sliceOK U4 fU4 0 3 := by decide +kernel
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply joinSlice cU4_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by
  have e := expand_refute 12516335 2120489 10395846 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 6 1 [r4] (by decide +kernel) (by simpa [B4,fB4] using hB4) (by simpa [U4,fU4] using hU4)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4]
set_option maxRecDepth 100000 in
theorem done : SubRefute 12516335 9 1 := job.cert (by decide +kernel) (ball_cons subG11983725k8 (ball_cons subG3994575k7 (ball_cons subG12513327k7 (ball_cons via12516288 (ball_cons subG11451115k7 (ball_cons via12250030 (ball_cons via11980845 (ball_cons via11983680 (ball_cons via3461965 (ball_cons subG10918505k6 (ball_cons via11717420 (ball_cons subG62415k6 (ball_cons via162279 (ball_cons via9853285 (ball_cons subG3993615k6 (ball_cons via3994560 (ball_cons subG11799405k5 (ball_cons via3461133 (ball_cons via3461952 (ball_cons via11448363 ball_nil)))))))))))))))))))) clear
end K12516335x9
theorem subG12516335k9 : SubRefute 12516335 9 1 := K12516335x9.done
namespace K8255455x10
theorem via7190208 : SubRefute 7190208 6 1 := Sym.reuse [(9,21),(10,18),(6,20),(7,19),(9,3),(22,0),(10,2),(7,1),(16,12),(16,14)] (by decide +kernel) subG3993615k6
theorem via7188507 : SubRefute 7188507 6 1 := Sym.reuse [(0,12),(3,14),(4,15),(1,13),(4,2),(16,3),(18,6),(21,8),(22,9),(19,7)] (by decide +kernel) subG62415k6
theorem via3994560 : SubRefute 3994560 6 1 := Sym.reuse [(20,18),(9,3),(8,0),(6,2),(7,1),(14,12)] (by decide +kernel) subG3993615k6
theorem via124830 : SubRefute 124830 6 1 := Sym.reuse [(3,21),(2,18),(4,20),(1,19),(9,3),(8,0),(10,2),(7,1),(14,12),(16,14)] (by decide +kernel) subG3993615k6
theorem via112347 : SubRefute 112347 6 1 := Sym.reuse [(9,21),(6,18),(10,20),(7,19),(4,2),(16,14)] (by decide +kernel) subG3993615k6
def job : Job := ⟨0x7df7df,0x615309,0x1ca4d6,0x7ffffffffffffffffffffffff,0x20820820820820,0x238e38e38e38a0,0xa,[(7722845,10),(6125015,8),(62415,7),(112347,7),(124830,7),(3993615,7),(3994560,7),(7188507,7),(7190208,7)]⟩
def w0 : W := ⟨0x1f,0x3fffff,0x700e01c0380700e01c03807,0x3fc7f8,0x700e01c0380700e01ffc7f8,0x1001000000000,0x0,0x1001000000000⟩
def w1 : W := ⟨0x7c0,0xfffffc00000,0x380700e01c0380700e01c038,0xf8ff1c00000,0x380700e01c038f8ff1c1c038,0x40040000000,0x0,0x40040000000⟩
def w2 : W := ⟨0x1f000,0x1ffffffff00000000000,0xc0180300600c0180300600c0,0x1cff9ff3f00000000000,0xc0181cff9ff3f180300600c0,0x0,0x0,0x0⟩
def w3 : W := ⟨0x7c0000,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0x1041000,0x0,0x1041000⟩
def w4 : W := ⟨0x41041,0x7ff000000007ff,0x1082104208410821042084108,0x6f7000000006f7,0x108210420846f7210420846f7,0x1000000,0x0,0x1000000⟩
def w5 : W := ⟨0x82082,0x0,0x2514a294528a514a294528a51,0x0,0x2514a294528a514a294528a51,0x1,0x0,0x1⟩
def w6 : W := ⟨0x104104,0x3ff800001ffc00000,0x40280500a0140280500a01402,0x1fe800000ff400000,0x402805009fec02804ff601402,0x1040000040000,0x0,0x1040000040000⟩
def w7 : W := ⟨0x208208,0xffe00000000ffe003ff800,0x801002004008010020040080,0xefe00000000efe003bf800,0x80efe20040080efe203bf880,0x40,0x0,0x40⟩
def w8 : W := ⟨0x410410,0x7ff001ffc0000000000000000,0x240480901202404809012024,0x7db001f6c0000000000000000,0x7db049f6c1202404809012024,0x1040001000,0x0,0x1040001000⟩
def r0 : St := ⟨0,0x218618628a2860,[w0,w1,w2,w4,w6,w7,w8]⟩
def r1 : St := ⟨0,0x21861861861860,[w0,w1,w3,w4,w6,w7,w8]⟩
def r2 : St := ⟨0,0x218a18a1861860,[w0,w2,w3,w4,w6,w7,w8]⟩
def r3 : St := ⟨0,0x22862861861860,[w1,w2,w3,w4,w6,w7,w8]⟩
def r4 : St := ⟨0,0x21861861861860,[w0,w1,w2,w3,w4,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4] := by rfl
def B0 := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r0
def fB0 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 1 s.ls s.pz s.ws
def U0 := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r0
def fU0 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 0 s.ls s.pz s.ws
def B1 := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r1
def fB1 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 1 s.ls s.pz s.ws
def U1 := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r1
def fU1 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 0 s.ls s.pz s.ws
def B2 := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r2
def fB2 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 1 s.ls s.pz s.ws
def U2 := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r2
def fU2 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 0 s.ls s.pz s.ws
def B3 := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r3
def fB3 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 1 s.ls s.pz s.ws
def U3 := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r3
def fU3 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 0 s.ls s.pz s.ws
def B4 := kidsLB 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r4
def fB4 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 1 s.ls s.pz s.ws
def U4 := kidsLU 8255455 0x7ffffffffffffffffffffffff 0x20820820820820 9 r4
def fU4 (s : St) := !noptF 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 9 0 s.ls s.pz s.ws
theorem cB0_0 : sliceOK B0 fB0 0 9 := by decide +kernel
theorem cB0_9 : sliceOK B0 fB0 9 9 := by decide +kernel
theorem cB0_18 : sliceOK B0 fB0 18 9 := by decide +kernel
theorem cB0_27 : sliceOK B0 fB0 27 9 := by decide +kernel
theorem cB0_36 : sliceOK B0 fB0 36 9 := by decide +kernel
theorem cB0_45 : sliceOK B0 fB0 45 9 := by decide +kernel
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply joinSlice cB0_0
  apply joinSlice cB0_9
  apply joinSlice cB0_18
  apply joinSlice cB0_27
  apply joinSlice cB0_36
  apply joinSlice cB0_45
  exact endSlices (by decide +kernel)
theorem cU0_0 : sliceOK U0 fU0 0 3 := by decide +kernel
theorem cU0_3 : sliceOK U0 fU0 3 3 := by decide +kernel
theorem cU0_6 : sliceOK U0 fU0 6 3 := by decide +kernel
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply joinSlice cU0_0
  apply joinSlice cU0_3
  apply joinSlice cU0_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by
  have e := expand_refute 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 7 1 [r0] (by decide +kernel) (by simpa [B0,fB0] using hB0) (by simpa [U0,fU0] using hU0)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB1_0 : sliceOK B1 fB1 0 10 := by decide +kernel
theorem cB1_10 : sliceOK B1 fB1 10 10 := by decide +kernel
theorem cB1_20 : sliceOK B1 fB1 20 10 := by decide +kernel
theorem cB1_30 : sliceOK B1 fB1 30 10 := by decide +kernel
theorem cB1_40 : sliceOK B1 fB1 40 10 := by decide +kernel
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply joinSlice cB1_0
  apply joinSlice cB1_10
  apply joinSlice cB1_20
  apply joinSlice cB1_30
  apply joinSlice cB1_40
  exact endSlices (by decide +kernel)
theorem cU1_0 : sliceOK U1 fU1 0 3 := by decide +kernel
theorem cU1_3 : sliceOK U1 fU1 3 3 := by decide +kernel
theorem cU1_6 : sliceOK U1 fU1 6 3 := by decide +kernel
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply joinSlice cU1_0
  apply joinSlice cU1_3
  apply joinSlice cU1_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by
  have e := expand_refute 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 7 1 [r1] (by decide +kernel) (by simpa [B1,fB1] using hB1) (by simpa [U1,fU1] using hU1)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB2_0 : sliceOK B2 fB2 0 9 := by decide +kernel
theorem cB2_9 : sliceOK B2 fB2 9 9 := by decide +kernel
theorem cB2_18 : sliceOK B2 fB2 18 9 := by decide +kernel
theorem cB2_27 : sliceOK B2 fB2 27 9 := by decide +kernel
theorem cB2_36 : sliceOK B2 fB2 36 9 := by decide +kernel
theorem cB2_45 : sliceOK B2 fB2 45 9 := by decide +kernel
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply joinSlice cB2_0
  apply joinSlice cB2_9
  apply joinSlice cB2_18
  apply joinSlice cB2_27
  apply joinSlice cB2_36
  apply joinSlice cB2_45
  exact endSlices (by decide +kernel)
theorem cU2_0 : sliceOK U2 fU2 0 3 := by decide +kernel
theorem cU2_3 : sliceOK U2 fU2 3 3 := by decide +kernel
theorem cU2_6 : sliceOK U2 fU2 6 3 := by decide +kernel
theorem hU2 : U2.all fU2 = true := by
  change (U2.drop 0).all fU2 = true
  apply joinSlice cU2_0
  apply joinSlice cU2_3
  apply joinSlice cU2_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by
  have e := expand_refute 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 7 1 [r2] (by decide +kernel) (by simpa [B2,fB2] using hB2) (by simpa [U2,fU2] using hU2)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB3_0 : sliceOK B3 fB3 0 9 := by decide +kernel
theorem cB3_9 : sliceOK B3 fB3 9 9 := by decide +kernel
theorem cB3_18 : sliceOK B3 fB3 18 9 := by decide +kernel
theorem cB3_27 : sliceOK B3 fB3 27 9 := by decide +kernel
theorem cB3_36 : sliceOK B3 fB3 36 9 := by decide +kernel
theorem cB3_45 : sliceOK B3 fB3 45 9 := by decide +kernel
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply joinSlice cB3_0
  apply joinSlice cB3_9
  apply joinSlice cB3_18
  apply joinSlice cB3_27
  apply joinSlice cB3_36
  apply joinSlice cB3_45
  exact endSlices (by decide +kernel)
theorem cU3_0 : sliceOK U3 fU3 0 3 := by decide +kernel
theorem cU3_3 : sliceOK U3 fU3 3 3 := by decide +kernel
theorem cU3_6 : sliceOK U3 fU3 6 3 := by decide +kernel
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply joinSlice cU3_0
  apply joinSlice cU3_3
  apply joinSlice cU3_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by
  have e := expand_refute 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 7 1 [r3] (by decide +kernel) (by simpa [B3,fB3] using hB3) (by simpa [U3,fU3] using hU3)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB4_0 : sliceOK B4 fB4 0 1 := by decide +kernel
theorem cB4_1 : sliceOK B4 fB4 1 1 := by decide +kernel
theorem cB4_2 : sliceOK B4 fB4 2 1 := by decide +kernel
theorem cB4_3 : sliceOK B4 fB4 3 1 := by decide +kernel
theorem cB4_4 : sliceOK B4 fB4 4 1 := by decide +kernel
theorem cB4_5 : sliceOK B4 fB4 5 1 := by decide +kernel
theorem cB4_6 : sliceOK B4 fB4 6 1 := by decide +kernel
theorem cB4_7 : sliceOK B4 fB4 7 1 := by decide +kernel
theorem cB4_8 : sliceOK B4 fB4 8 1 := by decide +kernel
theorem cB4_9 : sliceOK B4 fB4 9 1 := by decide +kernel
theorem cB4_10 : sliceOK B4 fB4 10 1 := by decide +kernel
theorem cB4_11 : sliceOK B4 fB4 11 1 := by decide +kernel
theorem cB4_12 : sliceOK B4 fB4 12 1 := by decide +kernel
theorem cB4_13 : sliceOK B4 fB4 13 1 := by decide +kernel
theorem cB4_14 : sliceOK B4 fB4 14 1 := by decide +kernel
theorem cB4_15 : sliceOK B4 fB4 15 1 := by decide +kernel
theorem cB4_16 : sliceOK B4 fB4 16 1 := by decide +kernel
theorem cB4_17 : sliceOK B4 fB4 17 1 := by decide +kernel
theorem cB4_18 : sliceOK B4 fB4 18 1 := by decide +kernel
theorem cB4_19 : sliceOK B4 fB4 19 1 := by decide +kernel
theorem cB4_20 : sliceOK B4 fB4 20 1 := by decide +kernel
theorem cB4_21 : sliceOK B4 fB4 21 1 := by decide +kernel
theorem cB4_22 : sliceOK B4 fB4 22 1 := by decide +kernel
theorem cB4_23 : sliceOK B4 fB4 23 1 := by decide +kernel
theorem cB4_24 : sliceOK B4 fB4 24 1 := by decide +kernel
theorem cB4_25 : sliceOK B4 fB4 25 1 := by decide +kernel
theorem cB4_26 : sliceOK B4 fB4 26 1 := by decide +kernel
theorem cB4_27 : sliceOK B4 fB4 27 1 := by decide +kernel
theorem cB4_28 : sliceOK B4 fB4 28 1 := by decide +kernel
theorem cB4_29 : sliceOK B4 fB4 29 1 := by decide +kernel
theorem cB4_30 : sliceOK B4 fB4 30 1 := by decide +kernel
theorem cB4_31 : sliceOK B4 fB4 31 1 := by decide +kernel
theorem cB4_32 : sliceOK B4 fB4 32 1 := by decide +kernel
theorem cB4_33 : sliceOK B4 fB4 33 1 := by decide +kernel
theorem cB4_34 : sliceOK B4 fB4 34 1 := by decide +kernel
theorem cB4_35 : sliceOK B4 fB4 35 1 := by decide +kernel
theorem cB4_36 : sliceOK B4 fB4 36 1 := by decide +kernel
theorem cB4_37 : sliceOK B4 fB4 37 1 := by decide +kernel
theorem cB4_38 : sliceOK B4 fB4 38 1 := by decide +kernel
theorem cB4_39 : sliceOK B4 fB4 39 1 := by decide +kernel
theorem cB4_40 : sliceOK B4 fB4 40 1 := by decide +kernel
theorem cB4_41 : sliceOK B4 fB4 41 1 := by decide +kernel
theorem cB4_42 : sliceOK B4 fB4 42 1 := by decide +kernel
theorem cB4_43 : sliceOK B4 fB4 43 1 := by decide +kernel
theorem cB4_44 : sliceOK B4 fB4 44 1 := by decide +kernel
theorem cB4_45 : sliceOK B4 fB4 45 1 := by decide +kernel
theorem cB4_46 : sliceOK B4 fB4 46 1 := by decide +kernel
theorem cB4_47 : sliceOK B4 fB4 47 1 := by decide +kernel
theorem cB4_48 : sliceOK B4 fB4 48 1 := by decide +kernel
theorem cB4_49 : sliceOK B4 fB4 49 1 := by decide +kernel
theorem cB4_50 : sliceOK B4 fB4 50 1 := by decide +kernel
theorem cB4_51 : sliceOK B4 fB4 51 1 := by decide +kernel
theorem cB4_52 : sliceOK B4 fB4 52 1 := by decide +kernel
theorem cB4_53 : sliceOK B4 fB4 53 1 := by decide +kernel
theorem cB4_54 : sliceOK B4 fB4 54 1 := by decide +kernel
theorem cB4_55 : sliceOK B4 fB4 55 1 := by decide +kernel
theorem cB4_56 : sliceOK B4 fB4 56 1 := by decide +kernel
theorem cB4_57 : sliceOK B4 fB4 57 1 := by decide +kernel
theorem cB4_58 : sliceOK B4 fB4 58 1 := by decide +kernel
theorem cB4_59 : sliceOK B4 fB4 59 1 := by decide +kernel
theorem cB4_60 : sliceOK B4 fB4 60 1 := by decide +kernel
theorem cB4_61 : sliceOK B4 fB4 61 1 := by decide +kernel
theorem cB4_62 : sliceOK B4 fB4 62 1 := by decide +kernel
theorem cB4_63 : sliceOK B4 fB4 63 1 := by decide +kernel
theorem cB4_64 : sliceOK B4 fB4 64 1 := by decide +kernel
theorem cB4_65 : sliceOK B4 fB4 65 1 := by decide +kernel
theorem cB4_66 : sliceOK B4 fB4 66 1 := by decide +kernel
theorem cB4_67 : sliceOK B4 fB4 67 1 := by decide +kernel
theorem cB4_68 : sliceOK B4 fB4 68 1 := by decide +kernel
theorem cB4_69 : sliceOK B4 fB4 69 1 := by decide +kernel
theorem cB4_70 : sliceOK B4 fB4 70 1 := by decide +kernel
theorem cB4_71 : sliceOK B4 fB4 71 1 := by decide +kernel
theorem cB4_72 : sliceOK B4 fB4 72 1 := by decide +kernel
theorem cB4_73 : sliceOK B4 fB4 73 1 := by decide +kernel
theorem cB4_74 : sliceOK B4 fB4 74 1 := by decide +kernel
theorem cB4_75 : sliceOK B4 fB4 75 1 := by decide +kernel
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply joinSlice cB4_0
  apply joinSlice cB4_1
  apply joinSlice cB4_2
  apply joinSlice cB4_3
  apply joinSlice cB4_4
  apply joinSlice cB4_5
  apply joinSlice cB4_6
  apply joinSlice cB4_7
  apply joinSlice cB4_8
  apply joinSlice cB4_9
  apply joinSlice cB4_10
  apply joinSlice cB4_11
  apply joinSlice cB4_12
  apply joinSlice cB4_13
  apply joinSlice cB4_14
  apply joinSlice cB4_15
  apply joinSlice cB4_16
  apply joinSlice cB4_17
  apply joinSlice cB4_18
  apply joinSlice cB4_19
  apply joinSlice cB4_20
  apply joinSlice cB4_21
  apply joinSlice cB4_22
  apply joinSlice cB4_23
  apply joinSlice cB4_24
  apply joinSlice cB4_25
  apply joinSlice cB4_26
  apply joinSlice cB4_27
  apply joinSlice cB4_28
  apply joinSlice cB4_29
  apply joinSlice cB4_30
  apply joinSlice cB4_31
  apply joinSlice cB4_32
  apply joinSlice cB4_33
  apply joinSlice cB4_34
  apply joinSlice cB4_35
  apply joinSlice cB4_36
  apply joinSlice cB4_37
  apply joinSlice cB4_38
  apply joinSlice cB4_39
  apply joinSlice cB4_40
  apply joinSlice cB4_41
  apply joinSlice cB4_42
  apply joinSlice cB4_43
  apply joinSlice cB4_44
  apply joinSlice cB4_45
  apply joinSlice cB4_46
  apply joinSlice cB4_47
  apply joinSlice cB4_48
  apply joinSlice cB4_49
  apply joinSlice cB4_50
  apply joinSlice cB4_51
  apply joinSlice cB4_52
  apply joinSlice cB4_53
  apply joinSlice cB4_54
  apply joinSlice cB4_55
  apply joinSlice cB4_56
  apply joinSlice cB4_57
  apply joinSlice cB4_58
  apply joinSlice cB4_59
  apply joinSlice cB4_60
  apply joinSlice cB4_61
  apply joinSlice cB4_62
  apply joinSlice cB4_63
  apply joinSlice cB4_64
  apply joinSlice cB4_65
  apply joinSlice cB4_66
  apply joinSlice cB4_67
  apply joinSlice cB4_68
  apply joinSlice cB4_69
  apply joinSlice cB4_70
  apply joinSlice cB4_71
  apply joinSlice cB4_72
  apply joinSlice cB4_73
  apply joinSlice cB4_74
  apply joinSlice cB4_75
  exact endSlices (by decide +kernel)
theorem cU4_0 : sliceOK U4 fU4 0 3 := by decide +kernel
theorem cU4_3 : sliceOK U4 fU4 3 3 := by decide +kernel
theorem cU4_6 : sliceOK U4 fU4 6 3 := by decide +kernel
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply joinSlice cU4_0
  apply joinSlice cU4_3
  apply joinSlice cU4_6
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by
  have e := expand_refute 8255455 6378249 1877206 0x7ffffffffffffffffffffffff 0x20820820820820 7 1 [r4] (by decide +kernel) (by simpa [B4,fB4] using hB4) (by simpa [U4,fU4] using hU4)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4]
set_option maxRecDepth 100000 in
theorem done : SubRefute 8255455 10 1 := job.cert (by decide +kernel) (ball_cons subG7722845k9 (ball_cons subG6125015k7 (ball_cons subG62415k6 (ball_cons via112347 (ball_cons via124830 (ball_cons subG3993615k6 (ball_cons via3994560 (ball_cons via7188507 (ball_cons via7190208 ball_nil))))))))) clear
end K8255455x10
theorem subG8255455k10 : SubRefute 8255455 10 1 := K8255455x10.done
namespace K28998219483x8
theorem via28991141595 : SubRefute 0x6c001b6db 7 1 := Sym.reuse [(13,1),(31,7),(13,19),(31,13),(16,5),(34,11),(4,23),(10,17),(12,3),(30,9),(0,21),(6,15),(6,4),(33,10),(12,22),(30,16)] (by decide +kernel) subG15445690k7
theorem via26850203225 : SubRefute 0x640659659 7 1 := Sym.reuse [(12,3),(30,5),(18,2),(6,4),(16,9),(34,11),(22,8),(33,17),(21,14)] (by decide +kernel) subG253821k7
def job : Job := ⟨0x6c06db6db,0x440611209,0x2800ca4d2,0x7ffffffffffffffffffffffff,0x820,0x820,0x8,[(0x640659659,8),(0x6c001b6db,8)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x6c06db6db 8 1 := job.cert (by decide +kernel) (ball_cons via26850203225 (ball_cons via28991141595 ball_nil)) clear
end K28998219483x8
theorem subG28998219483k8 : SubRefute 0x6c06db6db 8 1 := K28998219483x8.done
namespace K24702186967x8
theorem via24696157655 : SubRefute 0x5c00175d7 7 1 := Sym.reuse [(13,1),(31,7),(31,13),(31,19),(16,5),(34,11),(10,17),(4,23),(14,0),(32,6),(8,12),(2,18),(8,3),(30,9),(32,15),(14,21)] (by decide +kernel) subG11451115k7
def job : Job := ⟨0x5c05d75d7,0x440415101,0x1801c24d6,0xffffffffffffffffffffffff,0x820,0x820,0x8,[(6125015,8),(0x5c00175d7,8)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x5c05d75d7 8 1 := job.cert (by decide +kernel) (ball_cons subG6125015k7 (ball_cons via24696157655 ball_nil)) clear
end K24702186967x8
theorem subG24702186967k8 : SubRefute 0x5c05d75d7 8 1 := K24702186967x8.done
namespace K16244605x10
def job : Job := ⟨0xf7df7d,0x615b29,0x968454,0x7ffffffffffffffffffffffff,0x820,0x820,0xa,[(7722845,10),(14114165,10)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 16244605 10 1 := job.cert (by decide +kernel) (ball_cons subG7722845k9 (ball_cons subG14114165k9 ball_nil)) clear
end K16244605x10
theorem subG16244605k10 : SubRefute 16244605 10 1 := K16244605x10.done
namespace K56922430837x10
theorem via22554170688 : SubRefute 0x540555540 6 1 := Sym.reuse [(12,5),(30,11),(6,17),(18,23),(14,0),(32,6),(8,12),(20,18),(16,3),(34,9),(10,15),(22,21)] (by decide +kernel) subG10918505k6
theorem via22548665685 : SubRefute 0x540015555 6 1 := Sym.reuse [(16,5),(34,11),(10,17),(4,23),(14,0),(32,6),(8,12),(2,18),(8,3),(30,9),(32,15),(14,21)] (by decide +kernel) subG10918505k6
theorem via39728601445 : SubRefute 0x940025965 6 1 := Sym.reuse [(11,3),(5,0),(17,2),(35,4),(8,9),(17,6),(14,8),(32,10),(17,15),(5,12),(5,14),(30,16)] (by decide +kernel) subG120669k6
theorem via220533 : SubRefute 220533 6 1 := Sym.reuse [(5,3),(11,9),(17,15)] (by decide +kernel) subG120669k6
theorem via14114112 : SubRefute 14114112 6 1 := Sym.reuse [(20,18),(10,4),(8,0),(11,5),(6,2),(14,12)] (by decide +kernel) subG14110773k6
theorem via22554084693 : SubRefute 0x540540555 6 1 := Sym.reuse [(8,22),(32,23),(2,18),(6,4),(30,5),(34,11)] (by decide +kernel) subG13897077k6
theorem via56908320117 : SubRefute 0xd40000d75 7 1 := Sym.reuse [(5,12),(4,6),(2,18),(30,5),(35,17),(34,11),(32,23),(34,16),(8,22)] (by decide +kernel) subG13048945k7
theorem via55834791220 : SubRefute 0xd00034d34 7 1 := Sym.reuse [(8,0),(14,12),(2,6),(32,18),(11,5),(35,23),(10,4),(34,22)] (by decide +kernel) subG13048945k7
theorem via52626197617 : SubRefute 0xc40c40c71 7 1 := Sym.reuse [(30,12),(35,17),(34,16)] (by decide +kernel) subG13048945k7
theorem via13847860 : SubRefute 13847860 7 1 := Sym.reuse [(8,0),(14,12),(2,6),(20,18),(11,5),(10,4)] (by decide +kernel) subG13048945k7
theorem via56922427445 : SubRefute 0xd40d75035 7 1 := Sym.reuse [(14,21),(2,18),(32,23),(17,33),(5,30),(12,3),(16,9),(4,6),(34,11),(22,8)] (by decide +kernel) subG48330181485k7
theorem via56922430784 : SubRefute 0xd40d75d40 8 1 := Sym.reuse [(11,16),(17,4),(35,10),(23,28),(8,12),(14,0),(32,6),(20,24),(32,17),(8,5),(30,11),(18,29),(35,15),(30,3),(34,9),(22,27)] (by decide +kernel) subG956538489k8
theorem via39738300773 : SubRefute 0x940965965 7 1 := Sym.reuse [(11,3),(5,0),(17,2),(35,4),(23,1),(8,9),(17,6),(14,8),(32,10),(20,7),(17,15),(5,12),(5,14),(30,16),(18,13)] (by decide +kernel) subG128991k7
theorem via22554170709 : SubRefute 0x540555555 7 1 := Sym.reuse [(14,21),(8,22),(32,23),(2,18),(12,3),(6,4),(30,5),(16,9),(34,11)] (by decide +kernel) subG15994749k7
theorem via56908537205 : SubRefute 0xd40035d75 8 1 := Sym.reuse [(0,21),(5,22),(4,23),(2,18),(30,9),(35,10),(34,11),(32,6),(32,15),(34,16),(35,17),(8,12),(8,3),(35,4),(34,5),(14,0)] (by decide +kernel) subG15179385k8
def job : Job := ⟨0xd40d75d75,0x440415921,0x900960454,0xfffffffffffffffffffffffff,0x820820820820820820820820820820,0x8e38238e38e38e28a28a28a18a2861,0xa,[(0xd40035d75,9),(0xd40d40d75,9),(0x540555555,8),(0x940965965,8),(0xd40d75d40,9),(0xd40d75035,8),(13048945,8),(13847860,8),(0xc40c40c71,8),(0xd00034d34,8),(0xd40000d75,8),(13897077,7),(0x540540555,7),(14110773,7),(14114112,7),(220533,7),(0x940025965,7),(14114165,10),(0x540015555,7),(0x540555540,7)]⟩
def w0 : W := ⟨0x35,0xfffff,0xc0300c0300c0300c0300c03,0xff3fc,0xc0300c0300c0300c03ff3fc,0x40000001000000000000001000000,0x0,0x40000001000000000000001000000⟩
def w1 : W := ⟨0xd40,0xfffff00000,0x300c0300c0300c0300c0300c,0xfcff300000,0x300c0300c0300cfcff30300c,0x40000000000040000000,0x0,0x40000000000040000000⟩
def w2 : W := ⟨0x35000,0x3fffffff0000000000,0x401004010040100401004010,0x3effbfef0000000000,0x4010043effbfef0401004010,0x1041001000000000040,0x0,0x1041001000000000040⟩
def w3 : W := ⟨0xd40000,0xffc00000000000000000,0x380e0380e0380e0380e0380e0,0xc7c00000000000000000,0x380e0c7ce0380e0380e0380e0,0x1001040000001040000000000001,0x0,0x1001040000001040000000000001⟩
def w4 : W := ⟨0xd40000000,0xfffff00000000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff00000000000000000000,0x3fcffc0300c0300c0300c0300,0x40041040040000041000000000,0x0,0x40041040040000041000000000⟩
def w5 : W := ⟨0x40041041,0x3ff00000003ff00000003ff,0x902409024090240902409024,0x3db00000003db00000003db,0x93db09024093db09024093db,0x40040000000000,0x0,0x40040000000000⟩
def w6 : W := ⟨0x100104104,0xffc00003ff00000,0x5054150541505415054150541,0xaf800002be00000,0x5054150541af941506be50541,0x1001000000000,0x0,0x1001000000000⟩
def w7 : W := ⟨0x400410410,0xffc00fffff000000000000000,0x280a0280a0280a0280a0280a,0xfd400fd7f5000000000000000,0xfd40afd7f50280a0280a0280a,0x1000000000000000000040000,0x0,0x1000000000000000000040000⟩
def w8 : W := ⟨0x800820820,0xffc00ffc00,0xa4290a4290a4290a4290a4290,0x5bc005bc00,0xa4290a4290a42905be905be90,0x41000000001000000000000001000,0x0,0x41000000001000000000000001000⟩
def r0 : St := ⟨0,0x8a28218a28a28a0820861860862820,[w0,w1,w2,w3,w5,w6,w7]⟩
def r1 : St := ⟨0,0x8618228a28a18a08208618608a1820,[w0,w1,w2,w3,w5,w6,w8]⟩
def r2 : St := ⟨0,0x8618218a28a18a0821862860861820,[w0,w1,w2,w3,w5,w7,w8]⟩
def r3 : St := ⟨0,0x8618218a28a18a08608a1860861820,[w0,w1,w2,w3,w6,w7,w8]⟩
def r4 : St := ⟨0,0x8618218a28a18a0820861860861820,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0,r1,r2,r3,r4] := by rfl
def B0 := kidsLB 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r0
def fB0 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U0 := kidsLU 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r0
def fU0 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B1 := kidsLB 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r1
def fB1 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U1 := kidsLU 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r1
def fU1 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B2 := kidsLB 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r2
def fB2 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U2 := kidsLU 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r2
def fU2 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B3 := kidsLB 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r3
def fB3 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U3 := kidsLU 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r3
def fU3 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
def B4 := kidsLB 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r4
def fB4 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 1 s.ls s.pz s.ws
def U4 := kidsLU 0xd40d75d75 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 r4
def fU4 (s : St) := !noptF 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 9 0 s.ls s.pz s.ws
theorem cB0_0 : sliceOK B0 fB0 0 8 := by decide +kernel
theorem cB0_8 : sliceOK B0 fB0 8 8 := by decide +kernel
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply joinSlice cB0_0
  apply joinSlice cB0_8
  exact endSlices (by decide +kernel)
theorem cU0_0 : sliceOK U0 fU0 0 3 := by decide +kernel
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply joinSlice cU0_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by
  have e := expand_refute 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r0] (by decide +kernel) (by simpa [B0,fB0] using hB0) (by simpa [U0,fU0] using hU0)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB1_0 : sliceOK B1 fB1 0 8 := by decide +kernel
theorem cB1_8 : sliceOK B1 fB1 8 8 := by decide +kernel
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply joinSlice cB1_0
  apply joinSlice cB1_8
  exact endSlices (by decide +kernel)
theorem cU1_0 : sliceOK U1 fU1 0 3 := by decide +kernel
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply joinSlice cU1_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h1 : job.reject r1 = true := by
  have e := expand_refute 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r1] (by decide +kernel) (by simpa [B1,fB1] using hB1) (by simpa [U1,fU1] using hU1)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB2_0 : sliceOK B2 fB2 0 9 := by decide +kernel
theorem cB2_9 : sliceOK B2 fB2 9 9 := by decide +kernel
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply joinSlice cB2_0
  apply joinSlice cB2_9
  exact endSlices (by decide +kernel)
theorem cU2_0 : sliceOK U2 fU2 0 3 := by decide +kernel
theorem hU2 : U2.all fU2 = true := by
  change (U2.drop 0).all fU2 = true
  apply joinSlice cU2_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h2 : job.reject r2 = true := by
  have e := expand_refute 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r2] (by decide +kernel) (by simpa [B2,fB2] using hB2) (by simpa [U2,fU2] using hU2)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB3_0 : sliceOK B3 fB3 0 9 := by decide +kernel
theorem cB3_9 : sliceOK B3 fB3 9 9 := by decide +kernel
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply joinSlice cB3_0
  apply joinSlice cB3_9
  exact endSlices (by decide +kernel)
theorem cU3_0 : sliceOK U3 fU3 0 3 := by decide +kernel
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply joinSlice cU3_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h3 : job.reject r3 = true := by
  have e := expand_refute 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r3] (by decide +kernel) (by simpa [B3,fB3] using hB3) (by simpa [U3,fU3] using hU3)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem cB4_0 : sliceOK B4 fB4 0 10 := by decide +kernel
theorem cB4_10 : sliceOK B4 fB4 10 10 := by decide +kernel
theorem cB4_20 : sliceOK B4 fB4 20 10 := by decide +kernel
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply joinSlice cB4_0
  apply joinSlice cB4_10
  apply joinSlice cB4_20
  exact endSlices (by decide +kernel)
theorem cU4_0 : sliceOK U4 fU4 0 3 := by decide +kernel
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply joinSlice cU4_0
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h4 : job.reject r4 = true := by
  have e := expand_refute 0xd40d75d75 0x440415921 0x900960454 0xfffffffffffffffffffffffff 0x820820820820820820820820820820 7 1 [r4] (by decide +kernel) (by simpa [B4,fB4] using hB4) (by simpa [U4,fU4] using hU4)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4]
set_option maxRecDepth 100000 in
theorem done : SubRefute 0xd40d75d75 10 1 := job.cert (by decide +kernel) (ball_cons via56908537205 (ball_cons subG56922213749k8 (ball_cons via22554170709 (ball_cons via39738300773 (ball_cons via56922430784 (ball_cons via56922427445 (ball_cons subG13048945k7 (ball_cons via13847860 (ball_cons via52626197617 (ball_cons via55834791220 (ball_cons via56908320117 (ball_cons subG13897077k6 (ball_cons via22554084693 (ball_cons subG14110773k6 (ball_cons via14114112 (ball_cons via220533 (ball_cons via39728601445 (ball_cons subG14114165k9 (ball_cons via22548665685 (ball_cons via22554170688 ball_nil)))))))))))))))))))) clear
end K56922430837x10
theorem subG56922430837k10 : SubRefute 0xd40d75d75 10 1 := K56922430837x10.done
namespace K1073737791x9
theorem via1022607420 : SubRefute 0x3cf3c03c 8 1 := Sym.reuse [(14,12),(2,6),(20,18),(26,24),(5,11),(4,10),(3,9)] (by decide +kernel) subG971480640k8
def job : Job := ⟨0x3ffff03f,0x8615029,0x379ea016,0x7fffffffffffffffffffffffffffffffff,0x20,0x20,0x9,[(0x3cf3c03c,9)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x3ffff03f 9 1 := job.cert (by decide +kernel) (ball_cons via1022607420 ball_nil) clear
end K1073737791x9
theorem subG1073737791k9 : SubRefute 0x3ffff03f 9 1 := K1073737791x9.done
namespace K33294251999x11
theorem via31146116928 : SubRefute 0x740740740 7 1 := Sym.reuse [(21,0),(22,12),(20,6),(9,5),(10,17),(8,11),(20,23),(33,4),(34,16),(32,10),(30,22)] (by decide +kernel) subG13048945k7
theorem via31138514781 : SubRefute 0x74000075d 7 1 := Sym.reuse [(3,12),(4,6),(2,18),(30,5),(33,17),(34,11),(32,23),(9,16),(8,22)] (by decide +kernel) subG13048945k7
theorem via30064887580 : SubRefute 0x70001c71c 7 1 := Sym.reuse [(8,0),(14,12),(2,6),(32,18),(9,5),(15,17),(3,11),(33,23),(10,4),(34,22)] (by decide +kernel) subG13048945k7
theorem via13962105664 : SubRefute 0x34034d340 7 1 := Sym.reuse [(8,0),(14,12),(20,6),(32,18),(9,5),(15,17),(21,11),(33,23),(20,4),(14,16),(32,10),(30,22)] (by decide +kernel) subG13048945k7
theorem via32220243870 : SubRefute 0x78079e79e 8 1 := Sym.reuse [(19,1),(20,2),(21,3),(10,6),(16,12),(22,0),(4,18),(34,30)] (by decide +kernel) subG16110121935k8
theorem via31146235712 : SubRefute 0x74075d740 8 1 := Sym.reuse [(22,21),(18,23),(20,18),(34,9),(33,10),(30,11),(32,6),(33,15),(34,16),(32,17),(8,12),(34,3),(33,4),(8,5),(14,0)] (by decide +kernel) subG15179385k8
theorem via31146233885 : SubRefute 0x74075d01d 8 1 := Sym.reuse [(14,21),(2,18),(32,23),(3,12),(33,17),(30,5),(16,9),(4,6),(22,8),(34,11)] (by decide +kernel) subG11983725k8
theorem via31138633565 : SubRefute 0x74001d75d 8 1 := Sym.reuse [(0,21),(3,22),(4,23),(2,18),(30,9),(33,10),(34,11),(32,6),(32,15),(30,16),(33,17),(8,12),(8,3),(32,4),(30,5),(14,0)] (by decide +kernel) subG15179385k8
theorem via31146116957 : SubRefute 0x74074075d 9 1 := Sym.reuse [(8,22),(32,23),(2,18),(6,4),(30,5),(34,11),(9,16),(33,17),(3,12),(21,14)] (by decide +kernel) subG14114165k9
theorem via31146235741 : SubRefute 0x74075d75d 10 1 := Sym.reuse [(14,21),(8,22),(32,23),(2,18),(12,3),(6,4),(30,5),(16,9),(34,11),(33,17)] (by decide +kernel) subG16244605k10
def job : Job := ⟨0x7c07df7df,0x440615309,0x3801ca4d6,0x3ffffffffffffffffffffffffffffffffffffff,0x820820820820820820820820,0x8e38e38a28a28a28a1861820,0xb,[(8255455,11),(0x74075d75d,11),(7722845,10),(0x74074075d,10),(0x7c07df01f,10),(0x74001d75d,9),(0x74075d01d,9),(0x74075d740,9),(0x3c03cf3cf,9),(0x5c05d75d7,9),(0x6c06db6db,9),(0x78079e79e,9),(0x34034d340,8),(0x70001c71c,8),(0x74000075d,8),(0x740740740,8)]⟩
def w0 : W := ⟨0x1f,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,0x40001000000040000000000,0x0,0x40001000000040000000000⟩
def w1 : W := ⟨0x7c0,0xfffffff0000000,0x3800e003800e003800e003800e003800e0038,0xff1ffc70000000,0x3800e003800e003800e0038ff1ffc700e0038,0x1001000000,0x0,0x1001000000⟩
def w2 : W := ⟨0x1f000,0x3ffffffffff00000000000000,0xc003000c003000c003000c003000c003000c0,0x3f3ffcfff3f00000000000000,0xc003000c00303f3ffcfff3f03000c003000c0,0x41000000000000000040000,0x0,0x41000000000000000040000⟩
def w3 : W := ⟨0x7c0000,0x3ffffffc000000000000000000000000,0x7001c007001c007001c007001c007001c00700,0x38ffe3fc000000000000000000000000,0x7001c038ffe3fc7001c007001c007001c00700,0x1040000000000040000000,0x0,0x1040000000000040000000⟩
def w4 : W := ⟨0x7c0000000,0x3ffffffc0000000000000000000000000000000,0x3800e003800e003800e003800e003800e003800,0x7ff1ffc0000000000000000000000000000000,0x7ff1fff800e003800e003800e003800e003800,0x1001,0x0,0x1001⟩
def w5 : W := ⟨0x40041041,0xfffc00000000000003fff00000000003fff,0x10804201080420108042010804201080420108,0xfbdc00000000000003ef700000000003ef7,0x108fbdc10804201080423ef704201080423ef7,0x40040000000000000000,0x0,0x40040000000000000000⟩
def w6 : W := ⟨0x80082082,0x0,0xa512944a512944a512944a512944a512944a51,0x0,0xa512944a512944a512944a512944a512944a51,0x41041000000041040041040,0x0,0x41041000000041040041040⟩
def w7 : W := ⟨0x100104104,0xfffc0000003fff0000000,0x140250094025009402500940250094025009402,0xaff40000002bfd0000000,0x140250094025009402aff5402500abfd5009402,0x1000000000000000,0x0,0x1000000000000000⟩
def w8 : W := ⟨0x200208208,0xfffc0000000000fffc000fffc000,0x208082020808202080820208082020808202080,0x7dfc00000000007dfc0007dfc000,0x208082020807dfe08082020807dfe0807dfe080,0x40000000000000,0x0,0x40000000000000⟩
def w9 : W := ⟨0x400410410,0x3fff0003fff0003fff000000000000000000000,0x2400900240090024009002400900240090024,0x3fdb0003fdb0003fdb000000000000000000000,0x3fdb0093fdb0093fdb009002400900240090024,0x1000001000000000000,0x0,0x1000001000000000000⟩
def r0 : St := ⟨0,0x861861861861861860821820,[w0,w1,w2,w3,w5,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
theorem recover : job.roots = [r0] := by rfl
def B0 := kidsLB 0x7c07df7df 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 10 r0
def fB0 (s : St) := !noptF 0x7c07df7df 0x440615309 0x3801ca4d6 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 10 1 s.ls s.pz s.ws
def U0 := kidsLU 0x7c07df7df 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 10 r0
def fU0 (s : St) := !noptF 0x7c07df7df 0x440615309 0x3801ca4d6 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 10 0 s.ls s.pz s.ws
theorem cB0_0 : sliceOK B0 fB0 0 5 := by decide +kernel
theorem cB0_5 : sliceOK B0 fB0 5 5 := by decide +kernel
theorem cB0_10 : sliceOK B0 fB0 10 5 := by decide +kernel
theorem cB0_15 : sliceOK B0 fB0 15 5 := by decide +kernel
theorem cB0_20 : sliceOK B0 fB0 20 5 := by decide +kernel
theorem cB0_25 : sliceOK B0 fB0 25 5 := by decide +kernel
theorem cB0_30 : sliceOK B0 fB0 30 5 := by decide +kernel
theorem cB0_35 : sliceOK B0 fB0 35 5 := by decide +kernel
theorem cB0_40 : sliceOK B0 fB0 40 5 := by decide +kernel
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply joinSlice cB0_0
  apply joinSlice cB0_5
  apply joinSlice cB0_10
  apply joinSlice cB0_15
  apply joinSlice cB0_20
  apply joinSlice cB0_25
  apply joinSlice cB0_30
  apply joinSlice cB0_35
  apply joinSlice cB0_40
  exact endSlices (by decide +kernel)
theorem cU0_0 : sliceOK U0 fU0 0 3 := by decide +kernel
theorem cU0_3 : sliceOK U0 fU0 3 3 := by decide +kernel
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply joinSlice cU0_0
  apply joinSlice cU0_3
  exact endSlices (by decide +kernel)
set_option maxRecDepth 100000 in
theorem h0 : job.reject r0 = true := by
  have e := expand_refute 0x7c07df7df 0x440615309 0x3801ca4d6 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 8 1 [r0] (by decide +kernel) (by simpa [B0,fB0] using hB0) (by simpa [U0,fU0] using hU0)
  simpa only [Job.reject, job,Nat.reduceAdd,List.all_cons,List.all_nil,Bool.and_true] using e
theorem clear : job.clear = true := by
  change job.roots.all job.reject = true
  rw [recover]
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0]
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x7c07df7df 11 1 := job.cert (by decide +kernel) (ball_cons subG8255455k10 (ball_cons via31146235741 (ball_cons subG7722845k9 (ball_cons via31146116957 (ball_cons subG33294250015k9 (ball_cons via31138633565 (ball_cons via31146233885 (ball_cons via31146235712 (ball_cons subG16110121935k8 (ball_cons subG24702186967k8 (ball_cons subG28998219483k8 (ball_cons via32220243870 (ball_cons via13962105664 (ball_cons via30064887580 (ball_cons via31138514781 (ball_cons via31146116928 ball_nil)))))))))))))))) clear
end K33294251999x11
theorem subG33294251999k11 : SubRefute 0x7c07df7df 11 1 := K33294251999x11.done
namespace K65514495869x11
theorem via31146235741 : SubRefute 0x74075d75d 10 1 := Sym.reuse [(14,21),(8,22),(32,23),(2,18),(12,3),(6,4),(30,5),(16,9),(34,11),(33,17)] (by decide +kernel) subG16244605k10
def job : Job := ⟨0xf40f7df7d,0x440615b29,0xb00968454,0xfffffffffffffffffffffffffffffffffffffff,0x820,0x820,0xb,[(0x74075d75d,11),(0xd40d75d75,11)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0xf40f7df7d 11 1 := job.cert (by decide +kernel) (ball_cons via31146235741 (ball_cons subG56922430837k10 ball_nil)) clear
end K65514495869x11
theorem subG65514495869k11 : SubRefute 0xf40f7df7d 11 1 := K65514495869x11.done
namespace K67662512127x12
def job : Job := ⟨0xfc0ffffff,0x440615b29,0xb809ea4d6,0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820,0x820,0xc,[(0x7c07df7df,12),(0xf40f7df7d,12)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0xfc0ffffff 12 1 := job.cert (by decide +kernel) (ball_cons subG33294251999k11 (ball_cons subG65514495869k11 ball_nil)) clear
end K67662512127x12
theorem subG67662512127k12 : SubRefute 0xfc0ffffff 12 1 := K67662512127x12.done
namespace K1073741823x12
theorem via1073741760 : SubRefute 0x3fffffc0 9 1 := Sym.reuse [(26,24),(20,18),(9,3),(10,4),(8,0),(11,5),(6,2),(7,1),(14,12)] (by decide +kernel) subG1073737791k9
theorem via971480697 : SubRefute 0x39e79e79 10 1 := Sym.reuse [(0,8),(12,14),(6,2),(18,20),(24,26),(5,11),(4,10),(3,9)] (by decide +kernel) subG1022611260k10
theorem via788724719 : SubRefute 0x2f02fbef 9 1 := Sym.reuse [(27,21),(24,18),(26,20),(29,23),(25,19)] (by decide +kernel) subG12516335k9
def job : Job := ⟨0x3fffffff,0x8615b29,0x379ea4d6,0xffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820,0x228a2861862,0xc,[(0x2f02fbef,10),(8255455,11),(0x39e79e79,11),(0x3cf3cf3c,11),(14114165,10),(0x3ffff03f,10),(0x3fffffc0,10)]⟩
theorem fromHot (b : Bool) : ((!decide (b = true)) = true) → ((!b) = true) := by
  cases b <;> decide
theorem oneRoot (p : Job) (s : St) (hr : p.roots = [s]) (hs : p.reject s = true) : p.clear = true := by
  change p.roots.all p.reject = true
  rw [hr,List.all_cons,hs]; rfl
set_option maxHeartbeats 0 in
theorem clear : job.clear = true := oneRoot job Hotspot.root Hotspot.exhaustiveStart (fromHot (noptF 1073741823 140598057 933143766 105312291668557186697918027683670432318895095400549111254310977535 2233928386592 12 1 Hotspot.root.ls Hotspot.root.pz Hotspot.root.ws) Hotspot.hotspotDone)
set_option maxRecDepth 100000 in
theorem done : SubRefute 0x3fffffff 12 1 := job.cert (by decide +kernel) (ball_cons via788724719 (ball_cons subG8255455k10 (ball_cons via971480697 (ball_cons subG1022611260k10 (ball_cons subG14114165k9 (ball_cons subG1073737791k9 (ball_cons via1073741760 ball_nil))))))) clear
end K1073741823x12
theorem subG1073741823k12 : SubRefute 0x3fffffff 12 1 := K1073741823x12.done
namespace K68719476735x13
def job : Job := ⟨0xfffffffff,0x448615b29,0xbb79ea4d6,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820,0x820,0xd,[(0x3fffffff,13),(0xfc0ffffff,13)]⟩
theorem clear : job.clear = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem done : SubRefute 0xfffffffff 13 1 := job.cert (by decide +kernel) (ball_cons subG1073741823k12 (ball_cons subG67662512127k12 ball_nil)) clear
end K68719476735x13
theorem subG68719476735k13 : SubRefute 0xfffffffff 13 1 := K68719476735x13.done
section CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (0x448615b29 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact subG68719476735k13 hb

end CircP
end PEqualNP.Outside.V_meta_124955__k14.Search

namespace PEqualNP.Outside.V_meta_124955__k14.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.or, [2, 9]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.or, [1, 13]⟩,
      ⟨GateOp.and, [15, 16]⟩,
      ⟨GateOp.or, [1, 12]⟩,
      ⟨GateOp.or, [13, 5]⟩,
      ⟨GateOp.or, [12, 19]⟩,
      ⟨GateOp.and, [14, 20]⟩,
      ⟨GateOp.or, [17, 21]⟩,
      ⟨GateOp.or, [11, 19]⟩,
      ⟨GateOp.and, [18, 23]⟩,
      ⟨GateOp.or, [22, 24]⟩], 25⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_124955__k14.Wit

open PEqualNP.Outside.V_meta_124955__k14.Wit PEqualNP.Outside.V_meta_124955__k14.Search in
theorem PEqualNP.Outside.V_meta_124955__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 0x448615b29 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 0x448615b29 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hnot hr
  have huc : uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [isNotOp]
  by_contra hlt
  exact refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr
