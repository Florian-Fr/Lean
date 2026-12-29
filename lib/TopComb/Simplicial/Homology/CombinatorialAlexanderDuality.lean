module

public import TopComb.GraphComplexes.AlexanderDuality

/-!
# Combinatorial Alexander duality in all degrees

Let `S` be a simplicial complex on a finite nonempty ground set `V` with `n` elements, given as a
family of subsets of `V` that contains with a set all its subsets. The empty family, the family that
consists of the empty set, and the family of all subsets are allowed. The Alexander dual `S*`
consists of the subsets of `V` whose complement is not in `S` (`TopComb.SetChain.dualFaces`). For
every commutative ring `R` and every integer `i` there is an isomorphism

  `H̃_i(S; R) ≅ H̃^{n - i - 3}(S*; R)`

(`TopComb.IntGraded.alexanderDualityEquiv`). The degrees are integers, so the reduced homology and
cohomology in degree `-1` are included.

* `TopComb.IntGraded.chains R S i`: the free module on the sets in `S` with `i + 1` elements;
* `TopComb.IntGraded.cobd R S`: the coboundary, which maps a set `s` to the sum with signs of the
  sets in `S` that have one element more than `s` and contain `s`;
* `TopComb.IntGraded.Homology R S i`, `TopComb.IntGraded.Cohomology R S i`: cycles modulo
  boundaries and cocycles modulo coboundaries. In degrees `i ≥ 0` the homology is
  `TopComb.SetChain.RedHom` (`TopComb.IntGraded.homologyEquivRedHom`).
* `TopComb.IntGraded.not_nonempty_equiv_of_isEmpty`: for the empty ground set and the complex whose
  only face is the empty set the two modules are not isomorphic, so the ground set has to be
  nonempty.

The proof is the one of A. Björner and M. Tancer. The complement of sets, with a sign, exchanges the
boundary of the chains of the full simplex modulo the chains of `S` with the coboundary of `S*`. The
full simplex has no reduced homology, hence the boundary gives an isomorphism from the homology of
the full simplex relative to `S` to the homology of `S`.

`TopComb.SetChain.alexanderDualityEquiv` is the duality for the degrees in which both sides have
nonnegative degree, for cochains that are functions on all sets.

## References

* A. Björner, M. Tancer, *Combinatorial Alexander duality — a short and elementary proof*,
  Discrete Comput. Geom. 42 (2009), 586–593, arXiv:0710.1172.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.IntGraded

variable {α : Type*} [LinearOrder α] [Fintype α] (R : Type*) [CommRing R] (S : Set (Finset α))

/-! ### Homology and cohomology with integer degrees -/

omit [LinearOrder α] [Fintype α] in
/-- The chains of `S` in degree `i`: the free module on the sets in `S` with `i + 1` elements. -/
def chains (i : ℤ) : Submodule R (Finset α →₀ R) :=
  Finsupp.supported R R {s | s ∈ S ∧ (#s : ℤ) = i + 1}

open Classical in
/-- The coboundary of a set `s`: the sum over the elements `v` outside `s` with `s ∪ {v} ∈ S` of the
sets `s ∪ {v}`, with the sign of `v` in `s ∪ {v}`. -/
def cobdFace (s : Finset α) : Finset α →₀ R :=
  ∑ v ∈ sᶜ with insert v s ∈ S, sgn R (insert v s) v • single (insert v s) 1

/-- The coboundary of the cochains of `S`. -/
def cobd : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) := linearCombination R (cobdFace R S)

omit [Fintype α] in
/-- The reduced cycles in degree `i`. -/
def cycles (i : ℤ) : Submodule R (Finset α →₀ R) := chains R S i ⊓ LinearMap.ker (bd R)

omit [Fintype α] in
/-- The boundaries in degree `i`. -/
def boundaries (i : ℤ) : Submodule R (Finset α →₀ R) := (chains R S (i + 1)).map (bd R)

omit [Fintype α] in
/-- The **reduced homology** `H̃_i(S; R)`, for an integer `i`: cycles modulo boundaries, as the
image of the cycles in the chains modulo boundaries. -/
abbrev Homology (i : ℤ) : Type _ := ↥((cycles R S i).map (boundaries R S i).mkQ)

/-- The reduced cocycles in degree `i`. -/
def cocycles (i : ℤ) : Submodule R (Finset α →₀ R) := chains R S i ⊓ LinearMap.ker (cobd R S)

/-- The coboundaries in degree `i`. -/
def coboundaries (i : ℤ) : Submodule R (Finset α →₀ R) := (chains R S (i - 1)).map (cobd R S)

/-- The **reduced cohomology** `H̃^i(S; R)`, for an integer `i`: cocycles modulo coboundaries, as
the image of the cocycles in the cochains modulo coboundaries. -/
abbrev Cohomology (i : ℤ) : Type _ := ↥((cocycles R S i).map (coboundaries R S i).mkQ)

variable {R S}

omit [LinearOrder α] [Fintype α] in
theorem mem_chains {i : ℤ} {x : Finset α →₀ R} :
    x ∈ chains R S i ↔ ∀ s, x s ≠ 0 → s ∈ S ∧ (#s : ℤ) = i + 1 := by
  simp only [chains, Finsupp.mem_supported, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff]
  rfl

/-- The coefficients of a coboundary. -/
theorem cobd_apply_of_mem (x : Finset α →₀ R) {t : Finset α} (ht : t ∈ S) :
    cobd R S x t = pair R x (bdFace R t) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [pair_bdFace]
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, pair_bdFace, pair_bdFace, pair_bdFace,
      ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [Finsupp.add_apply, mul_add]
  | single s r =>
    rw [cobd, linearCombination_single, Finsupp.smul_apply, cobdFace, Finsupp.finsetSum_apply,
      pair_bdFace, smul_eq_mul, Finset.mul_sum]
    by_cases h : ∃ v ∈ t, s = t.erase v
    · obtain ⟨v, hv, rfl⟩ := h
      have hins : insert v (t.erase v) = t := insert_erase hv
      rw [Finset.sum_eq_single v, Finset.sum_eq_single v, hins]
      · simp [mul_comm]
      · intro w hw hwv
        rw [Finsupp.single_eq_of_ne, mul_zero]
        intro h
        have h1 : w ∈ t.erase w := h ▸ mem_erase.2 ⟨hwv, hw⟩
        simp at h1
      · exact fun h => absurd hv h
      · intro w hw hwv
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, mul_zero]
        intro h
        have h1 : v ∈ insert w (t.erase v) := h ▸ hv
        simp [Ne.symm hwv] at h1
      · intro h
        exact absurd (mem_filter.2 ⟨by simp, by rwa [hins]⟩) h
    · rw [sum_eq_zero, sum_eq_zero]
      · intro v hv
        rw [Finsupp.single_eq_of_ne, mul_zero]
        exact fun h' => h ⟨v, hv, h'.symm⟩
      · intro v hv
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, mul_zero]
        rintro rfl
        have hvs : v ∉ s := by simpa using (mem_filter.1 hv).1
        exact h ⟨v, mem_insert_self v s, (erase_insert hvs).symm⟩

theorem cobd_apply_of_notMem (x : Finset α →₀ R) {t : Finset α} (ht : t ∉ S) :
    cobd R S x t = 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | single s r =>
    rw [cobd, linearCombination_single, Finsupp.smul_apply, cobdFace, Finsupp.finsetSum_apply,
      sum_eq_zero, smul_zero]
    intro v hv
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    rintro rfl
    exact ht (mem_filter.1 hv).2

/-- The coboundary is the dual map of the boundary: `⟨δ x, c⟩ = ⟨x, ∂ c⟩` for a chain `c` of `S`. -/
theorem pair_cobd (x : Finset α →₀ R) {i : ℤ} {c : Finset α →₀ R} (hc : c ∈ chains R S i) :
    pair R (cobd R S x) c = pair R x (bd R c) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  conv_rhs => rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [pair_single, bd_single, map_smul, smul_eq_mul,
    cobd_apply_of_mem x (mem_chains.1 hc s (Finsupp.mem_support_iff.1 hs)).1]

theorem exists_of_bd_apply_ne_zero {x : Finset α →₀ R} {t : Finset α} (h : bd R x t ≠ 0) :
    ∃ v ∉ t, x (insert v t) ≠ 0 := by
  rw [bd_apply] at h
  obtain ⟨v, hv, hvx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, (mem_sdiff.1 hv).2, right_ne_zero_of_mul hvx⟩

theorem bd_mem_chains (hS : IsLowerSet S) {i : ℤ} {x : Finset α →₀ R}
    (hx : x ∈ chains R S (i + 1)) : bd R x ∈ chains R S i := by
  refine mem_chains.2 fun t ht => ?_
  obtain ⟨v, hv, hvx⟩ := exists_of_bd_apply_ne_zero ht
  obtain ⟨h1, h2⟩ := mem_chains.1 hx _ hvx
  rw [card_insert_of_notMem hv] at h2
  exact ⟨hS (subset_insert v t) h1, by push_cast at h2; linarith⟩

/-- The boundaries are cycles. -/
theorem boundaries_le_cycles (hS : IsLowerSet S) (i : ℤ) : boundaries R S i ≤ cycles R S i := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨bd_mem_chains hS hx, bd_bd R x⟩

/-- In nonnegative degrees, the homology is `TopComb.SetChain.RedHom`. -/
def homologyEquivRedHom (S : Set (Finset α)) (d : ℕ) : Homology R S d ≃ₗ[R] RedHom R S d := by
  have h (m : ℕ) (i : ℤ) (hm : (m : ℤ) = i + 1) :
      chains R S i = Finsupp.supported R R (faces S m) := by
    unfold chains faces
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, ← hm, Nat.cast_inj]
  have h1 : cycles R S d = SetChain.cycles R S d := by
    rw [cycles, SetChain.cycles, h (d + 1) d (by push_cast; ring)]
  have h2 : boundaries R S d = SetChain.boundaries R S d := by
    rw [boundaries, SetChain.boundaries, h (d + 2) (d + 1) (by push_cast; ring)]
  unfold Homology
  rw [h1, h2]

omit [LinearOrder α] [Fintype α] in
theorem submoduleMap_mkQ_eq_iff {C B : Submodule R (Finset α →₀ R)} {x y : C} :
    B.mkQ.submoduleMap C x = B.mkQ.submoduleMap C y ↔ (x : Finset α →₀ R) - y ∈ B :=
  Subtype.ext_iff.trans (Submodule.Quotient.eq B)

/-! ### The duality -/

omit [LinearOrder α] [Fintype α] in
/-- Two surjective linear maps on the same module that identify the same elements have isomorphic
targets. -/
def equivOfSurjective {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module R N] [Module R P] (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ x y, f x = f y ↔ g x = g y) :
    N ≃ₗ[R] P :=
  have hk (x : M) : g (Function.surjInv hf (f x)) = g x := (h _ _).1 (Function.surjInv_eq hf _)
  LinearEquiv.ofBijective
    { toFun := fun n => g (Function.surjInv hf n)
      map_add' := fun a b => by
        obtain ⟨x, rfl⟩ := hf a
        obtain ⟨y, rfl⟩ := hf b
        rw [← map_add, hk, hk, hk, map_add]
      map_smul' := fun r a => by
        obtain ⟨x, rfl⟩ := hf a
        rw [← map_smul, hk, hk, map_smul, RingHom.id_apply] }
    ⟨fun a b hab => by
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      exact (h x y).2 ((hk x).symm.trans (hab.trans (hk y))), fun p => by
      obtain ⟨x, rfl⟩ := hg p
      exact ⟨f x, hk x⟩⟩

variable (R) in
/-- The chain `t ↦ ± x(tᶜ)` of a chain `x` of the full simplex. -/
def compl : (Finset α →₀ R) ≃ₗ[R] (Finset α →₀ R) :=
  (complDual R).trans (Finsupp.linearEquivFunOnFinite R R (Finset α)).symm

theorem coe_compl (x : Finset α →₀ R) : (compl R x : Finset α → R) = complDual R x := rfl

theorem compl_apply (x : Finset α →₀ R) (t : Finset α) :
    compl R x t = dualSign R t * x tᶜ := rfl

theorem dualSign_mul_eq_zero {t : Finset α} {r : R} : dualSign R t * r = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  have := congrArg (dualSign R t * ·) h
  simpa [← mul_assoc, dualSign_mul_self] using this

theorem compl_apply_eq_zero {x : Finset α →₀ R} {t : Finset α} : compl R x t = 0 ↔ x tᶜ = 0 :=
  dualSign_mul_eq_zero

theorem mem_dualFaces {t : Finset α} : t ∈ dualFaces S ↔ tᶜ ∉ S := Iff.rfl

/-- The complement exchanges the boundary and the coboundary. -/
theorem cobd_compl_apply (x : Finset α →₀ R) {t : Finset α} (ht : tᶜ ∉ S) :
    cobd R (dualFaces S) (compl R x) t = compl R (bd R x) t := by
  rw [cobd_apply_of_mem _ (mem_dualFaces.2 ht), coe_compl, pair_complDual_bdFace, coe_compl]

variable {i d : ℤ}

/-- The complement exchanges the sets outside `S` with `i + 2` elements and the sets in the dual
with `d + 1` elements. -/
theorem compl_mem_chains (hid : i + d + 3 = Fintype.card α) {x : Finset α →₀ R} :
    compl R x ∈ chains R (dualFaces S) d ↔ x ∈ chains R Sᶜ (i + 1) := by
  have hc (t : Finset α) : (#tᶜ : ℤ) = Fintype.card α - #t := by
    rw [card_compl, Nat.cast_sub (card_le_univ t)]
  rw [mem_chains, mem_chains]
  constructor
  · intro h s hs
    have h1 := h sᶜ (by rwa [Ne, compl_apply_eq_zero, compl_compl])
    rw [mem_dualFaces, compl_compl, hc] at h1
    exact ⟨h1.1, by linarith [h1.2]⟩
  · intro h t ht
    rw [Ne, compl_apply_eq_zero] at ht
    have h1 := h _ ht
    rw [hc] at h1
    exact ⟨h1.1, by linarith [h1.2]⟩

omit [Fintype α] in
/-- The full simplex on a nonempty set has no reduced homology. -/
theorem exists_bd_eq [Nonempty α] {z : Finset α →₀ R} (hz : z ∈ chains R Set.univ i)
    (hbz : bd R z = 0) : ∃ y ∈ chains R Set.univ (i + 1), bd R y = z := by
  obtain ⟨v⟩ := ‹Nonempty α›
  refine ⟨cone R v z, mem_chains.2 fun s hs => ?_, by rw [bd_cone_eq, hbz, map_zero, sub_zero]⟩
  obtain ⟨t, ht, hv, rfl⟩ := exists_of_cone_apply_ne_zero R hs
  exact ⟨trivial, by
    rw [card_insert_of_notMem hv, Nat.cast_add, (mem_chains.1 hz t ht).2, Nat.cast_one]⟩

omit [LinearOrder α] [Fintype α] in
theorem chains_mono {T : Set (Finset α)} (h : S ⊆ T) : chains R S i ≤ chains R T i :=
  Finsupp.supported_mono fun _ hs => ⟨h hs.1, hs.2⟩

omit [LinearOrder α] [Fintype α] in
/-- A chain of the full simplex is the sum of a chain of `S` and of a chain on the other sets. -/
theorem exists_add_eq (S : Set (Finset α)) {x : Finset α →₀ R} (hx : x ∈ chains R Set.univ i) :
    ∃ y ∈ chains R S i, ∃ z ∈ chains R Sᶜ i, y + z = x := by
  classical
  refine ⟨x.filter (· ∈ S), mem_chains.2 fun s hs => ?_, x.filter (· ∉ S),
    mem_chains.2 fun s hs => ?_, Finsupp.filter_add_filter_not x _⟩
  · by_cases h : s ∈ S
    · rw [Finsupp.filter_apply_pos _ _ h] at hs
      exact ⟨h, (mem_chains.1 hx s hs).2⟩
    · exact absurd (Finsupp.filter_apply_neg _ _ h) hs
  · by_cases h : s ∈ S
    · exact absurd (Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 h)) hs
    · rw [Finsupp.filter_apply_pos (· ∉ S) _ h] at hs
      exact ⟨h, (mem_chains.1 hx s hs).2⟩

omit [LinearOrder α] [Fintype α] in
theorem apply_eq_zero_of_notMem {x : Finset α →₀ R} (hx : x ∈ chains R S i) {s : Finset α}
    (hs : s ∉ S) : x s = 0 := by
  by_contra h
  exact hs (mem_chains.1 hx s h).1

/-- The boundary of a chain outside `S` that corresponds to a cocycle of the dual is a cycle of
`S`. -/
theorem bd_mem_cycles_iff (hid : i + d + 3 = Fintype.card α) {x : Finset α →₀ R}
    (hx : x ∈ chains R Sᶜ (i + 1)) :
    bd R x ∈ cycles R S i ↔ compl R x ∈ cocycles R (dualFaces S) d := by
  have h0 : ∀ s, bd R x s ≠ 0 → (#s : ℤ) = i + 1 := fun s hs => (mem_chains.1 (bd_mem_chains
    (S := Set.univ) (fun _ _ _ _ => trivial) (chains_mono (Set.subset_univ _) hx)) s hs).2
  constructor
  · intro h
    refine ⟨(compl_mem_chains hid).2 hx, Finsupp.ext fun t => ?_⟩
    by_cases ht : tᶜ ∈ S
    · exact cobd_apply_of_notMem _ fun h' => mem_dualFaces.1 h' ht
    · rw [cobd_compl_apply x ht, compl_apply_eq_zero.2 (apply_eq_zero_of_notMem h.1 ht)]
      rfl
  · intro h
    refine ⟨mem_chains.2 fun s hs => ⟨?_, h0 s hs⟩, bd_bd R x⟩
    by_contra hsS
    apply hs
    have h1 := cobd_compl_apply x (t := sᶜ) (by rwa [compl_compl])
    rw [show cobd R (dualFaces S) (compl R x) = 0 from h.2] at h1
    have h2 := compl_apply_eq_zero.1 h1.symm
    rwa [compl_compl] at h2

theorem bd_mem_boundaries_iff [Nonempty α] (hS : IsLowerSet S) (hid : i + d + 3 = Fintype.card α)
    {x : Finset α →₀ R} (hx : x ∈ chains R Sᶜ (i + 1)) :
    bd R x ∈ boundaries R S i ↔ compl R x ∈ coboundaries R (dualFaces S) d := by
  have hid' : i + 1 + (d - 1) + 3 = Fintype.card α := by linarith
  constructor
  · rintro ⟨c, hc, hcx⟩
    obtain ⟨w, hw, hwx⟩ := exists_bd_eq (R := R) (z := x - c)
      (Submodule.sub_mem _ (chains_mono (Set.subset_univ _) hx)
        (chains_mono (Set.subset_univ _) hc)) (by rw [map_sub, hcx, sub_self])
    obtain ⟨u, hu, y, hy, huy⟩ := exists_add_eq S hw
    refine ⟨compl R y, (compl_mem_chains hid').2 hy, Finsupp.ext fun t => ?_⟩
    by_cases ht : tᶜ ∈ S
    · rw [cobd_apply_of_notMem _ fun h' => mem_dualFaces.1 h' ht, compl_apply_eq_zero.2]
      exact apply_eq_zero_of_notMem hx fun h => h ht
    · have h1 : bd R y = x - c - bd R u := by rw [← hwx, ← huy, map_add, add_sub_cancel_left]
      rw [cobd_compl_apply y ht, compl_apply, compl_apply, h1, Finsupp.sub_apply,
        Finsupp.sub_apply, apply_eq_zero_of_notMem hc ht,
        apply_eq_zero_of_notMem (bd_mem_chains hS hu) ht, sub_zero, sub_zero]
  · rintro ⟨y', hy', hyx⟩
    obtain ⟨y, rfl⟩ := (compl R).surjective y'
    have hy : y ∈ chains R Sᶜ (i + 1 + 1) := (compl_mem_chains hid').1 hy'
    refine ⟨x - bd R y, mem_chains.2 fun s hs => ?_, by rw [map_sub, bd_bd, sub_zero]⟩
    have hU : x - bd R y ∈ chains R Set.univ (i + 1) :=
      Submodule.sub_mem _ (chains_mono (Set.subset_univ _) hx)
        (bd_mem_chains (fun _ _ _ _ => trivial) (chains_mono (Set.subset_univ _) hy))
    refine ⟨?_, (mem_chains.1 hU s hs).2⟩
    by_contra hsS
    apply hs
    have h1 := cobd_compl_apply y (t := sᶜ) (by rwa [compl_compl])
    rw [hyx, ← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub] at h1
    have h2 := compl_apply_eq_zero.1 h1
    rwa [compl_compl] at h2

/-- **Combinatorial Alexander duality** (Theorem 1.1 of A. Björner and M. Tancer, *Combinatorial
Alexander duality — a short and elementary proof*, 2009, arXiv:0710.1172). Let `S` be a simplicial
complex on a nonempty ground set with `n` elements, and let `i` and `d` be integers with
`i + d + 3 = n`. Over every commutative ring, the reduced homology of `S` in degree `i` is
isomorphic to the reduced cohomology of the Alexander dual in degree `d`. -/
def alexanderDualityEquiv [Nonempty α] (hS : IsLowerSet S) (hid : i + d + 3 = Fintype.card α) :
    Homology R S i ≃ₗ[R] Cohomology R (dualFaces S) d := by
  have hsymm : ∀ φ ∈ cocycles R (dualFaces S) d, (compl R).symm φ ∈ chains R Sᶜ (i + 1) :=
    fun φ hφ => (compl_mem_chains hid).1 (by rw [LinearEquiv.apply_symm_apply]; exact hφ.1)
  let Ψ : cocycles R (dualFaces S) d →ₗ[R] cycles R S i :=
    (bd R ∘ₗ (compl R).symm.toLinearMap).restrict fun φ hφ =>
      (bd_mem_cycles_iff hid (hsymm φ hφ)).2 (by rwa [LinearEquiv.apply_symm_apply])
  refine (equivOfSurjective (((coboundaries R (dualFaces S) d).mkQ).submoduleMap _)
    (((boundaries R S i).mkQ).submoduleMap _ ∘ₗ Ψ) (LinearMap.submoduleMap_surjective _ _)
    ?_ fun φ ψ => ?_).symm
  · intro a
    obtain ⟨⟨z, hz, hbz⟩, rfl⟩ := LinearMap.submoduleMap_surjective _ _ a
    obtain ⟨x, hx, hxz⟩ := exists_bd_eq (chains_mono (Set.subset_univ _) hz) hbz
    obtain ⟨u, hu, y, hy, huy⟩ := exists_add_eq S hx
    have hyc : bd R y ∈ cycles R S i := by
      have h1 : bd R y = z - bd R u := by rw [← hxz, ← huy, map_add, add_sub_cancel_left]
      rw [h1]
      exact Submodule.sub_mem _ ⟨hz, hbz⟩ (boundaries_le_cycles hS i ⟨u, hu, rfl⟩)
    refine ⟨⟨compl R y, (bd_mem_cycles_iff hid hy).1 hyc⟩, ?_⟩
    refine submoduleMap_mkQ_eq_iff.2 ⟨-u, Submodule.neg_mem _ hu, ?_⟩
    change bd R (-u) = bd R ((compl R).symm (compl R y)) - z
    rw [LinearEquiv.symm_apply_apply, ← hxz, ← huy, map_add, map_neg]
    abel
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, submoduleMap_mkQ_eq_iff,
      submoduleMap_mkQ_eq_iff]
    have h1 := bd_mem_boundaries_iff hS hid (hsymm _ (Submodule.sub_mem _ φ.2 ψ.2))
    rw [LinearEquiv.apply_symm_apply, map_sub, map_sub] at h1
    exact h1.symm

variable (R) in
/-- **Combinatorial Alexander duality** (Theorem 1.1 of A. Björner and M. Tancer, 2009,
arXiv:0710.1172) in the usual form: `H̃_i(S; R) ≅ H̃^{n - i - 3}(S*; R)` for every simplicial
complex `S` on a nonempty ground set with `n` elements, every commutative ring `R` and every integer
`i`. -/
theorem nonempty_alexanderDuality [Nonempty α] (hS : IsLowerSet S) (i : ℤ) :
    Nonempty (Homology R S i ≃ₗ[R] Cohomology R (dualFaces S) (Fintype.card α - i - 3)) :=
  ⟨alexanderDualityEquiv hS (by ring)⟩

omit [Fintype α] in
/-- The dual of the dual is the complex. -/
theorem dualFaces_dualFaces [Fintype α] (S : Set (Finset α)) : dualFaces (dualFaces S) = S := by
  ext s
  rw [mem_dualFaces, mem_dualFaces, compl_compl, not_not]

/-- For the empty ground set, the complex whose only face is the empty set has nonzero homology in
degree `-1`, and its Alexander dual has no faces. The ground set in
`TopComb.IntGraded.nonempty_alexanderDuality` has to be nonempty. -/
theorem not_nonempty_equiv_of_isEmpty [IsEmpty α] [Nontrivial R] :
    ¬Nonempty (Homology R ({∅} : Set (Finset α)) (-1) ≃ₗ[R]
      Cohomology R (dualFaces ({∅} : Set (Finset α))) (Fintype.card α - (-1) - 3)) := by
  rintro ⟨e⟩
  have hall : ∀ s : Finset α, s = ∅ := fun s => Finset.eq_empty_of_isEmpty s
  have h1 : ∀ j, ∀ x ∈ chains R (dualFaces ({∅} : Set (Finset α))) j, x = 0 := fun j x hx =>
    Finsupp.ext fun s => apply_eq_zero_of_notMem hx fun h => h (hall _)
  have h2 : Subsingleton (Homology R ({∅} : Set (Finset α)) (-1)) := by
    refine e.toEquiv.subsingleton_congr.2 ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := LinearMap.submoduleMap_surjective _ _ a
    obtain ⟨y, rfl⟩ := LinearMap.submoduleMap_surjective _ _ b
    exact congrArg _ (Subtype.ext ((h1 _ _ x.2.1).trans (h1 _ _ y.2.1).symm))
  have hz : single (∅ : Finset α) (1 : R) ∈ cycles R {∅} (-1) :=
    ⟨Finsupp.single_mem_supported R _ ⟨rfl, by simp⟩, by
      exact LinearMap.mem_ker.2 (by rw [bd_single_one, bdFace, Finset.sum_empty])⟩
  have h3 := submoduleMap_mkQ_eq_iff.1 (h2.elim
    ((boundaries R ({∅} : Set (Finset α)) (-1)).mkQ.submoduleMap (cycles R {∅} (-1)) ⟨_, hz⟩)
    ((boundaries R ({∅} : Set (Finset α)) (-1)).mkQ.submoduleMap (cycles R {∅} (-1)) 0))
  obtain ⟨y, hy, hyz⟩ := h3
  have hy0 : y = 0 := Finsupp.ext fun s => by
    by_contra h
    have h4 := (mem_chains.1 hy s h).2
    rw [hall s] at h4
    simp at h4
  have h5 : single (∅ : Finset α) (1 : R) = 0 := by
    rw [hy0, map_zero] at hyz
    exact (hyz.trans (sub_zero _)).symm
  simp at h5

end TopComb.IntGraded
