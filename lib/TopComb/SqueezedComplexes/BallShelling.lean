module

public import TopComb.Shelling.RestrictionFaces
public import TopComb.SqueezedComplexes.BallOrder

/-!
# Shellings of relative squeezed balls

Let `D` be an initial set of tuples, and let `E ⊆ lowered D` be a set that contains every member of
`D` below one of its members. The facets of the relative squeezed ball are the unions of pairs
`facet a` for `a ∈ D ∖ E`. They are ordered by `ballLT`.

* `TopComb.Squeezed.ballFace`: the restriction face of a facet, which depends only on `D`.
* `TopComb.Squeezed.exists_ballLT_of_mem_ballFace`,
  `TopComb.Squeezed.not_ballFace_subset_of_ballLT`: the two conditions for a restriction face.
* `TopComb.Squeezed.isShellingOrder_facet`: **the order `ballLT` of the facets is a shelling
  order.**

## References

* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Theorem 4.10.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.Squeezed

/-- The elements `a p + 1` for the `p` such that `D` does not contain `a` with the entries after `p`
raised by one, and the elements `a p` for the `p` such that `D` contains `a` with the entries from
`p` on raised by one. -/
def upperFace {t : ℕ} (D : Finset (Fin t → ℕ)) (a : Fin t → ℕ) : Finset ℕ :=
  ((univ.filter fun p : Fin t => raiseFrom (p + 1) a ∉ D).image fun p => a p + 1) ∪
    (univ.filter fun p : Fin t => raiseFrom p a ∈ D).image a

/-- **The restriction face of a facet of a relative squeezed ball.** It is `upperFace D a`, except
if `a ∉ lowered D` and `a 0 = 1`, when it is the restriction face of the tuple of the other pairs in
the slice of `D`. -/
def ballFace : ∀ t : ℕ, Finset (Fin t → ℕ) → (Fin t → ℕ) → Finset ℕ
  | 0, _, _ => ∅
  | t + 1, D, a =>
    if a ∉ lowered D ∧ a 0 = 1 then (ballFace t (slice D 1) (shiftTail a)).image (· + 2)
    else upperFace D a

variable {t : ℕ} {tot : List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop} {v : ℕ}

theorem mem_upperFace {D : Finset (Fin t → ℕ)} {a : Fin t → ℕ} : v ∈ upperFace D a ↔
    (∃ p : Fin t, raiseFrom (p + 1) a ∉ D ∧ a p + 1 = v) ∨
      ∃ p : Fin t, raiseFrom p a ∈ D ∧ a p = v := by
  simp [upperFace]

theorem upperFace_subset_facet (D : Finset (Fin t → ℕ)) (a : Fin t → ℕ) :
    upperFace D a ⊆ facet a := fun v hv => by
  rcases mem_upperFace.1 hv with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
  · exact right_mem_facet a p
  · exact left_mem_facet a p

theorem ballFace_succ_of {D : Finset (Fin (t + 1) → ℕ)} {a : Fin (t + 1) → ℕ}
    (h : a ∉ lowered D ∧ a 0 = 1) :
    ballFace (t + 1) D a = (ballFace t (slice D 1) (shiftTail a)).image (· + 2) := ite_eq_left h

theorem ballFace_succ_of_not {D : Finset (Fin (t + 1) → ℕ)} {a : Fin (t + 1) → ℕ}
    (h : ¬ (a ∉ lowered D ∧ a 0 = 1)) : ballFace (t + 1) D a = upperFace D a := ite_eq_right h

/-- Raised tuples and slices. -/
theorem raiseFrom_shiftTail_mem_iff {D : Finset (Fin (t + 1) → ℕ)} (hD : IsInitialSet D)
    {a : Fin (t + 1) → ℕ} (ha : a ∈ D) (i : ℕ) :
    raiseFrom i (shiftTail a) ∈ slice D (a 0) ↔ raiseFrom (i + 1) a ∈ D := by
  rw [mem_slice_iff fun a ha => (hD.isAdmissible a ha).isSpaced, ← raiseFrom_consShift,
    consShift_shiftTail (hD.isAdmissible a ha).isSpaced]

/-- The set `upperFace` of the slice, translated, is contained in `upperFace`. -/
theorem upperFace_slice_subset {D : Finset (Fin (t + 1) → ℕ)} (hD : IsInitialSet D)
    {a : Fin (t + 1) → ℕ} (ha : a ∈ D) :
    (upperFace (slice D (a 0)) (shiftTail a)).image (· + (a 0 + 1)) ⊆ upperFace D a := by
  have hs := (hD.isAdmissible a ha).isSpaced
  intro v hv
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
  refine mem_upperFace.2 ?_
  rcases mem_upperFace.1 hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [raiseFrom_shiftTail_mem_iff hD ha] at hp
    refine .inl ⟨p.succ, by rwa [Fin.val_succ], ?_⟩
    rw [← shiftTail_apply hs]
    omega
  · rw [raiseFrom_shiftTail_mem_iff hD ha] at hp
    exact .inr ⟨p.succ, by rwa [Fin.val_succ], (shiftTail_apply hs p).symm⟩

theorem ballFace_subset_upperFace {D : Finset (Fin t → ℕ)} (hD : IsInitialSet D) {a : Fin t → ℕ}
    (ha : a ∈ D) : ballFace t D a ⊆ upperFace D a := by
  induction t with
  | zero => exact empty_subset _
  | succ t ih =>
    by_cases h : a ∉ lowered D ∧ a 0 = 1
    · rw [ballFace_succ_of h]
      have h1 := upperFace_slice_subset hD ha
      have h2 := ih (hD.slice (a 0)) (shiftTail_mem_slice ha)
      rw [h.2] at h1 h2
      exact (image_subset_image h2).trans h1
    · rw [ballFace_succ_of_not h]

theorem ballFace_subset_facet {D : Finset (Fin t → ℕ)} (hD : IsInitialSet D) {a : Fin t → ℕ}
    (ha : a ∈ D) : ballFace t D a ⊆ facet a :=
  (ballFace_subset_upperFace hD ha).trans (upperFace_subset_facet D a)

/-! ### The first condition -/

/-- The tuple `pushLeft a p` comes before `a`. -/
theorem pushLeft_ballLT {D : Finset (Fin t → ℕ)} (hD : IsInitialSet D) {a : Fin t → ℕ} (ha : a ∈ D)
    {p : Fin t} (hp : raiseFrom (p + 1) a ∉ D) (hp1 : a p ≠ 2 * p + 1) :
    pushLeft a p ∉ lowered D ∧ ballLT t tot D (pushLeft a p) a := by
  induction t generalizing tot with
  | zero => exact p.elim0
  | succ t ih =>
    have hadm := hD.isAdmissible a ha
    have hG := (hD.pushLeft_mem_iff ha p).2 hp1
    have hGadm := hD.isAdmissible _ hG
    have hGL : pushLeft a p ∉ lowered D := by
      rw [hD.mem_lowered_iff hGadm]
      refine fun h => hp (hD.mem_of_le _ h _ (hadm.raiseFrom _) fun q => ?_)
      rw [raiseFrom_zero, raiseFrom]
      have h1 := le_pushLeft a p q
      split_ifs with h2
      · exact h1
      · exact (congrArg (· + 1) (pushLeft_of_lt a (Fin.lt_def.2 (by omega)))).ge
    have haL : a ∉ lowered D := by
      rw [hD.mem_lowered_iff hadm]
      exact fun h => hp (hD.mem_raiseFrom_mono hadm (Nat.zero_le _) h)
    refine ⟨hGL, (ballLT_of_notMem_of_notMem haL hGL).2 ?_⟩
    rcases lt_or_eq_of_le (show pushLeft a p 0 ≤ a 0 from pushLeft_le a p 0) with h0 | h0
    · exact .inl h0
    · refine .inr ⟨h0, ?_⟩
      cases p using Fin.cases with
      | zero =>
        rw [pushLeft_self] at h0
        have := hadm.one_le 0
        omega
      | succ p =>
        have h1 : shiftTail (pushLeft a p.succ) = pushLeft (shiftTail a) p := by
          funext q
          have h2 := shiftTail_apply hadm.isSpaced q
          have h3 := shiftTail_apply hadm.isSpaced p
          rw [shiftTail, h0, pushLeft, pushLeft]
          simp only [Fin.succ_le_succ_iff, Fin.val_succ, ← h2, ← h3]
          split_ifs <;> omega
        rw [h1]
        refine (ih (hD.slice _) (shiftTail_mem_slice ha) ?_ ?_).2
        · rwa [raiseFrom_shiftTail_mem_iff hD ha]
        · intro h2
          have h3 := shiftTail_apply hadm.isSpaced p
          have h4 := hGadm.one_le 0
          have h5 := (hGadm.isSpaced).add_le (Fin.zero_le p.succ)
          have h6 := hGadm.two_mul_lt p.succ
          rw [pushLeft_self, h0] at h5
          rw [pushLeft_self] at h6
          simp only [Fin.val_zero, Fin.val_succ] at h5 h6 hp1
          omega

/-- The tuple `pushRight a p` comes before `a`. -/
theorem pushRight_ballLT {D : Finset (Fin t → ℕ)} (hD : IsInitialSet D) (h : IsCompatible t tot D)
    {a : Fin t → ℕ} (ha : a ∈ D) {p : Fin t} (hp : raiseFrom p a ∈ D) :
    pushRight a p ∈ D ∧ ballLT t tot D (pushRight a p) a := by
  induction t generalizing tot with
  | zero => exact p.elim0
  | succ t ih =>
    have hadm := hD.isAdmissible a ha
    have hGadm := hadm.pushRight p
    have hG : pushRight a p ∈ D := hD.mem_of_le _ hp _ hGadm fun q => by
      rw [raiseFrom]
      split_ifs with h1
      · exact (pushRight_of_lt a h1).le
      · exact pushRight_le a p q
    refine ⟨hG, ?_⟩
    have hlt : a < pushRight a p := lt_of_le_of_ne (le_pushRight a p) (pushRight_ne a p).symm
    by_cases haL : a ∈ lowered D
    · by_cases hGL : pushRight a p ∈ lowered D
      · exact (ballLT_of_mem_of_mem haL hGL).2 (h.1.of_lt _ haL _ hGL hlt)
      · exact ballLT_of_notMem_of_mem haL hGL
    have hGL : pushRight a p ∉ lowered D := fun hGL =>
      haL (hD.lowered.mem_of_le _ hGL _ hadm hlt.le)
    refine (ballLT_of_notMem_of_notMem haL hGL).2 ?_
    cases p using Fin.cases with
    | zero => exact absurd ((hD.mem_lowered_iff hadm).2 hp) haL
    | succ p =>
      have h0 : pushRight a p.succ 0 = a 0 := pushRight_of_lt a p.succ_pos
      have h1 : shiftTail (pushRight a p.succ) = pushRight (shiftTail a) p := by
        funext q
        have h2 := shiftTail_apply hadm.isSpaced q
        have h3 := shiftTail_apply hadm.isSpaced p
        rw [shiftTail, h0, pushRight, pushRight]
        simp only [Fin.succ_le_succ_iff, Fin.val_succ, ← h2, ← h3]
        split_ifs <;> omega
      refine .inr ⟨h0, ?_⟩
      rw [h1]
      exact (ih (hD.slice _) (h.2 _) (shiftTail_mem_slice ha)
        ((raiseFrom_shiftTail_mem_iff hD ha p).2 (by rwa [Fin.val_succ] at hp))).2

/-- **The first condition for a restriction face.** If an element of the restriction face is removed
from `facet a`, the remaining set is contained in an earlier facet. -/
theorem exists_ballLT_of_mem_ballFace {D E : Finset (Fin t → ℕ)} (hD : IsInitialSet D)
    (h : IsCompatible t tot D) (hE : E ⊆ lowered D) (hE' : ∀ b ∈ E, ∀ a ∈ D, a ≤ b → a ∈ E)
    {a : Fin t → ℕ} (ha : a ∈ D) (haE : a ∉ E) (hv : v ∈ ballFace t D a) :
    ∃ b ∈ D, b ∉ E ∧ ballLT t tot D b a ∧ (facet a).erase v ⊆ facet b := by
  induction t generalizing tot v with
  | zero => exact absurd hv (notMem_empty v)
  | succ t ih =>
    have hadm := hD.isAdmissible a ha
    by_cases hc : a ∉ lowered D ∧ a 0 = 1
    · rw [ballFace_succ_of hc] at hv
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      have hs := fun a ha => (hD.isAdmissible a ha).isSpaced
      have hsl := shiftTail_mem_slice ha
      have hsh := consShift_shiftTail hadm.isSpaced
      rw [hc.2] at hsl hsh
      have hsL := fun a ha => hs a (lowered_subset D ha)
      obtain ⟨b, hb, hbL, hlt, hle⟩ := ih (E := slice (lowered D) 1) (hD.slice 1) (h.2 1)
        (hD.slice_lowered_subset 1) (fun c hc c' hc' hle => by
          rw [mem_slice_iff hsL] at hc ⊢
          exact hD.lowered.mem_of_le _ hc _
            (hD.isAdmissible _ ((mem_slice_iff hs).1 hc')) (consShift_le_iff.2 hle)) hsl
        (fun h1 => hc.1 (hsh ▸ (mem_slice_iff hsL).1 h1)) hw
      rw [mem_slice_iff hs] at hb
      rw [mem_slice_iff hsL] at hbL
      refine ⟨_, hb, fun h1 => hbL (hE h1), (ballLT_of_notMem_of_notMem hc.1 hbL).2 (.inr
        ⟨hc.2.symm, ?_⟩), fun u hu => ?_⟩
      · rw [shiftTail_consShift, hc.2]
        exact hlt
      · obtain ⟨hu1, hu2⟩ := mem_erase.1 hu
        rw [← hsh, facet_consShift] at hu2
        rw [facet_consShift]
        rcases mem_union.1 hu2 with h1 | h1
        · exact mem_union_left _ h1
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
          exact mem_union_right _ (mem_image_of_mem _ (hle (mem_erase.2
            ⟨fun e => hu1 (by rw [e]), hx⟩)))
    · rw [ballFace_succ_of_not hc] at hv
      rcases mem_upperFace.1 hv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have haL : a ∉ lowered D := by
          rw [hD.mem_lowered_iff hadm]
          exact fun h => hp (hD.mem_raiseFrom_mono hadm (Nat.zero_le _) h)
        have hp1 : a p ≠ 2 * p + 1 := fun e => hc ⟨haL, hadm.eq_of_le p.zero_le e⟩
        obtain ⟨h1, h2⟩ := pushLeft_ballLT (tot := tot) hD ha hp hp1
        exact ⟨_, (hD.pushLeft_mem_iff ha p).2 hp1, fun h3 => h1 (hE h3), h2,
          erase_subset_facet_pushLeft hadm.isSpaced hadm.one_le p⟩
      · obtain ⟨h1, h2⟩ := pushRight_ballLT hD h ha hp
        exact ⟨_, h1, fun h3 => haE (hE' _ h3 a ha (le_pushRight a p)), h2,
          erase_subset_facet_pushRight hadm.isSpaced p⟩

/-! ### The second condition -/

/-- Let `a ∉ lowered D` and let `b` be a tuple with `b 0 < a 0` such that `facet b` contains
`upperFace D a`. Then `b ∈ lowered D`. -/
theorem mem_lowered_of_upperFace_subset {D : Finset (Fin (t + 1) → ℕ)} (hD : IsInitialSet D)
    {a b : Fin (t + 1) → ℕ} (ha : a ∈ D) (haL : a ∉ lowered D) (hb : IsAdmissible b)
    (hX : upperFace D a ⊆ facet b) (h0 : b 0 < a 0) : b ∈ lowered D := by
  have hadm := hD.isAdmissible a ha
  rw [hD.mem_lowered_iff hadm] at haL
  have key : ∀ n : ℕ, ∀ p : Fin (t + 1), (p : ℕ) = n →
      (raiseFrom p a ∈ D → b p ≤ a p) ∧ (raiseFrom p a ∉ D → b p < a p) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      obtain rfl : p = 0 := Fin.ext hp
      exact ⟨fun h => absurd h haL, fun _ => h0⟩
    | succ n ih =>
      intro p hp
      have hp' := p.2
      let q : Fin (t + 1) := ⟨n, by omega⟩
      have hqp : q < p := Fin.lt_def.2 (by simp only [q]; omega)
      have h1 := hadm.isSpaced q p hqp
      have h2 : b q ≤ a q := by
        by_cases h : raiseFrom q a ∈ D
        · exact (ih q rfl).1 h
        · exact ((ih q rfl).2 h).le
      have h3 : ∀ x, b q + 1 < x → x ∈ facet b → b p ≤ x := fun x hx hxb => by
        obtain ⟨f, hf⟩ := mem_facet.1 hxb
        have h4 : q < f := hb.isSpaced.strictMono.lt_iff_lt.1 (by omega)
        have h5 : p ≤ f := Fin.le_def.2 (by
          have := Fin.lt_def.1 h4
          simp only [q] at this
          omega)
        have := hb.isSpaced.strictMono.monotone h5
        omega
      refine ⟨fun h => h3 _ (by omega) (hX (mem_upperFace.2 (.inr ⟨p, h, rfl⟩))), fun h => ?_⟩
      have h4 : raiseFrom (q + 1) a ∉ D := by rwa [hp] at h
      have h5 : raiseFrom q a ∉ D := fun h5 =>
        h4 (hD.mem_raiseFrom_mono hadm (Nat.le_succ _) h5)
      have h6 := (ih q rfl).2 h5
      have h7 := h3 _ (by omega) (hX (mem_upperFace.2 (.inl ⟨q, h4, rfl⟩)))
      omega
  have hex : ∃ i, raiseFrom i a ∈ D := ⟨t + 1, by rwa [raiseFrom_of_le le_rfl]⟩
  classical
  rw [hD.mem_lowered_iff hb]
  refine hD.mem_of_le _ (Nat.find_spec hex) _ (hb.raiseFrom 0) fun q => ?_
  rw [raiseFrom_zero, raiseFrom]
  have h1 := key q q rfl
  split_ifs with h2
  · exact h1.2 (Nat.find_min hex h2)
  · exact Nat.succ_le_succ (h1.1 (hD.mem_raiseFrom_mono hadm (not_lt.1 h2) (Nat.find_spec hex)))

/-- **The second condition for a restriction face.** The restriction face of `facet a` is not
contained in an earlier facet. -/
theorem not_ballFace_subset_of_ballLT {D : Finset (Fin t → ℕ)} (hD : IsInitialSet D)
    (h : IsCompatible t tot D) {a b : Fin t → ℕ} (ha : a ∈ D) (hb : b ∈ D)
    (hlt : ballLT t tot D b a) : ¬ ballFace t D a ⊆ facet b := by
  induction t generalizing tot with
  | zero => exact hlt.elim
  | succ t ih =>
    intro hX
    have hadm := hD.isAdmissible a ha
    have hbadm := hD.isAdmissible b hb
    by_cases haL : a ∈ lowered D
    · -- the restriction face consists of all left elements
      rw [ballFace_succ_of_not fun hc => hc.1 haL] at hX
      have hba : b ≤ a := fun p => le_of_forall_mem_facet hbadm.isSpaced p
        (fun q r _ => hadm.isSpaced q r) fun q _ => hX (mem_upperFace.2 (.inr ⟨q,
          hD.mem_raiseFrom_mono hadm (Nat.zero_le _) ((hD.mem_lowered_iff hadm).1 haL), rfl⟩))
      have hbL := hD.lowered.mem_of_le a haL b hbadm hba
      rw [ballLT_of_mem_of_mem haL hbL] at hlt
      rcases hba.eq_or_lt with rfl | hba
      · exact h.1.irrefl _ haL hlt
      · exact h.1.asymm haL hbL hlt (h.1.of_lt _ hbL _ haL hba)
    have hbL : b ∉ lowered D := fun hbL => not_ballLT_of_mem_of_notMem haL hbL hlt
    rcases (ballLT_of_notMem_of_notMem haL hbL).1 hlt with h0 | ⟨h0, hlt⟩
    · have h1 := hbadm.one_le 0
      rw [ballFace_succ_of_not fun hc => by omega] at hX
      exact hbL (mem_lowered_of_upperFace_subset hD ha haL hbadm hX h0)
    · have hsub : (ballFace t (slice D (a 0)) (shiftTail a)).image (· + (a 0 + 1)) ⊆
          ballFace (t + 1) D a := by
        by_cases hc : a 0 = 1
        · rw [ballFace_succ_of ⟨haL, hc⟩, hc]
        · rw [ballFace_succ_of_not fun hc' => hc hc'.2]
          exact (image_subset_image (ballFace_subset_upperFace (hD.slice _)
            (shiftTail_mem_slice ha))).trans (upperFace_slice_subset hD ha)
      refine ih (hD.slice _) (h.2 _) (shiftTail_mem_slice ha) (h0 ▸ shiftTail_mem_slice hb) hlt
        fun w hw => ?_
      have h1 := hX (hsub (mem_image_of_mem _ hw))
      rw [← consShift_shiftTail hbadm.isSpaced, h0] at h1
      refine (add_mem_facet_consShift ?_).1 h1
      obtain ⟨q, hq⟩ := mem_facet.1 (ballFace_subset_facet (hD.slice _) (shiftTail_mem_slice ha) hw)
      have := ((hD.slice _).isAdmissible _ (shiftTail_mem_slice ha)).one_le q
      omega

/-! ### The shelling -/

/-- **The order of the facets of a relative squeezed ball is a shelling order.** The restriction
face of `facet a` is `ballFace t D a`. -/
theorem isShellingOrder_facet {D E : Finset (Fin t → ℕ)} (hD : IsInitialSet D)
    (h : IsCompatible t tot D) (hE : E ⊆ lowered D) (hE' : ∀ b ∈ E, ∀ a ∈ D, a ≤ b → a ∈ E)
    (ht : 1 ≤ t) {m : ℕ} {e : Fin m → Fin t → ℕ} (he : Set.range e = ((D \ E : Finset _) : Set _))
    (hlt : ∀ j k, j < k → ballLT t tot D (e j) (e k)) :
    IsShellingOrder (2 * t - 1) (fun j => facet (e j)) ∧
      ∀ j, restrictionSet (fun j => facet (e j)) j = ballFace t D (e j) := by
  have hmem : ∀ a ∈ ((D \ E : Finset _) : Set (Fin t → ℕ)), a ∈ D ∧ a ∉ E := fun a ha =>
    mem_sdiff.1 (mem_coe.1 ha)
  refine Shelling.isShellingOrder_of_relation (f := facet) (X := ballFace t D)
    (r := ballLT t tot D) (fun a ha => ?_) (fun a ha => ballFace_subset_facet hD (hmem a ha).1)
    (fun a ha v hv => ?_)
    (fun a ha b hb hba => not_ballFace_subset_of_ballLT hD h (hmem a ha).1 (hmem b hb).1 hba)
    (fun a ha b hb hab hba => ballLT_irrefl h (hmem a ha).1
      (ballLT_trans h (hmem a ha).1 (hmem b hb).1 (hmem a ha).1 hab hba)) he hlt
  · rw [(hD.isAdmissible a (hmem a ha).1).isSpaced.card_facet]
    omega
  · obtain ⟨b, h1, h2, h3, h4⟩ := exists_ballLT_of_mem_ballFace hD h hE hE' (hmem a ha).1
      (hmem a ha).2 hv
    exact ⟨b, mem_coe.2 (mem_sdiff.2 ⟨h1, h2⟩), h3, h4⟩

end TopComb.Squeezed
