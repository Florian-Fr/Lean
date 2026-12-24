module

public import TopComb.Cech.InfiniteSphere
public import TopComb.Cech.OrbitCylinderCohomology
public import TopComb.Cech.PuncturedManifold
public import TopComb.Cech.Tautness
public import TopComb.Dimension.Covering
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Acyclic inverse limits

For Theorem I.8.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 60: the inverse limit `X` of the sequence `⋯ → Y → Y → Y` of copies of a compact
Hausdorff space `Y`, with all maps equal to `g : Y → Y`.

* `inverseLimit g`: the limit, as a subspace of `ℕ → Y`; it is not empty for `Y ≠ ∅`
  (`nonempty_inverseLimit`);
* `coveringDimLE_inverseLimit`: `dim X ≤ dim Y`;
* `Cech.isAcyclic_inverseLimit_of_convex`: `X` is acyclic in Čech cohomology if `Y` is a compact
  convex set. For each `k` the space `Q = ℕ → Y` is deformed rel `X` into the closed set `Z k` of
  the sequences with `x i = g (x (i + 1))` for `i < k`, and every neighborhood of `X` contains a
  `Z k`.
  By tautness `Ȟⁿ(Q, X) = 0`.
* `Cech.isAcyclic_inverseLimit_sphere`: `X` is acyclic if `Y` is the unit sphere of a
  finite-dimensional normed space and `g` is homotopic to a constant map.
-/

@[expose] public section

noncomputable section

open Set Topology Metric CategoryTheory
open scoped unitInterval

namespace TopComb

section Limit

variable {Y : Type*} (g : Y → Y)

/-- **The inverse limit** of the sequence `⋯ → Y → Y → Y` with all maps equal to `g`. -/
def inverseLimit : Set (ℕ → Y) := {x | ∀ i, x i = g (x (i + 1))}

/-- The sequences which satisfy the first `k` conditions for the inverse limit. -/
def partialLimit (k : ℕ) : Set (ℕ → Y) := {x | ∀ i < k, x i = g (x (i + 1))}

/-- The sequence given by the entries `x i`, `i ≥ k`. -/
def shiftFrom (k : ℕ) (x : ℕ → Y) (i : ℕ) : Y := if i < k then g^[k - i] (x k) else x i

theorem iInter_partialLimit : ⋂ k, partialLimit g k = inverseLimit g := by
  ext x
  simp only [mem_iInter]
  exact ⟨fun h i => h (i + 1) i (Nat.lt_succ_self i), fun h _ i _ => h i⟩

theorem antitone_partialLimit : Antitone (partialLimit g) :=
  fun _ _ hkl _ hx i hi => hx i (hi.trans_le hkl)

theorem shiftFrom_mem (k : ℕ) (x : ℕ → Y) : shiftFrom g k x ∈ partialLimit g k := by
  intro i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have h1 : i + m + 1 - i = m + 1 := by omega
  rw [shiftFrom, ite_eq_left hi, h1, Function.iterate_succ_apply', shiftFrom]
  split_ifs with h2
  · have h3 : i + m + 1 - (i + 1) = m := by omega
    rw [h3]
  · obtain rfl : m = 0 := by omega
    rfl

variable {g} in
theorem iterate_apply_of_mem {x : ℕ → Y} (hx : x ∈ inverseLimit g) (i m : ℕ) :
    g^[m] (x (i + m)) = x i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ← add_assoc, ← hx (i + m), ih]

variable {g} in
theorem shiftFrom_of_mem {x : ℕ → Y} (hx : x ∈ inverseLimit g) (k : ℕ) : shiftFrom g k x = x := by
  funext i
  rw [shiftFrom]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : i + m + 1 - i = m + 1 := by omega
    rw [h1]
    exact iterate_apply_of_mem hx i (m + 1)
  · rfl

variable [TopologicalSpace Y]

variable {g} in
theorem continuous_shiftFrom (hg : Continuous g) (k : ℕ) : Continuous (shiftFrom g k) := by
  refine continuous_pi fun i => ?_
  unfold shiftFrom
  split_ifs with h
  · exact (hg.iterate _).comp (continuous_apply k)
  · exact continuous_apply i

variable [T2Space Y] {g} (hg : Continuous g)
include hg

theorem isClosed_partialLimit (k : ℕ) : IsClosed (partialLimit g k) := by
  simp only [partialLimit, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) (hg.comp (continuous_apply (i + 1)))

theorem isClosed_inverseLimit : IsClosed (inverseLimit g) := by
  rw [← iInter_partialLimit]
  exact isClosed_iInter (isClosed_partialLimit hg)

variable [CompactSpace Y]

/-- **The inverse limit of a sequence of nonempty compact spaces is not empty.** -/
theorem nonempty_inverseLimit [Nonempty Y] : (inverseLimit g).Nonempty := by
  rw [← iInter_partialLimit]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun k => antitone_partialLimit g k.le_succ)
    (fun k => ⟨_, shiftFrom_mem g k fun _ => Classical.arbitrary Y⟩)
    (isClosed_partialLimit hg 0).isCompact (isClosed_partialLimit hg)

/-- Every neighborhood of the inverse limit contains one of the sets `partialLimit g k`. -/
theorem exists_partialLimit_subset {N : Set (ℕ → Y)} (hN : N ∈ 𝓝ˢ (inverseLimit g)) :
    ∃ k, partialLimit g k ⊆ N :=
  exists_subset_nhds_of_isCompact (antitone_partialLimit g).directed_ge
    (fun k => (isClosed_partialLimit hg k).isCompact) (iInter_partialLimit g ▸ hN)

/-- **The covering dimension of the inverse limit** is at most that of `Y`. -/
theorem coveringDimLE_inverseLimit {n : ℕ} (hY : CoveringDimLE Y n) :
    CoveringDimLE (inverseLimit g) n := by
  intro ι _ U hU hcov
  have hXc : CompactSpace (inverseLimit g) :=
    isCompact_iff_compactSpace.1 (isClosed_inverseLimit hg).isCompact
  let π (k : ℕ) (x : inverseLimit g) : Y := x.1 k
  have hπ (k : ℕ) : Continuous (π k) := (continuous_apply k).comp continuous_subtype_val
  have hπg (k m : ℕ) (x) : g^[m] (π (k + m) x) = π k x := iterate_apply_of_mem x.2 k m
  -- each point has a neighborhood in a member of the covering which comes from one of the factors
  have hloc (x : inverseLimit g) : ∃ (k : ℕ) (V : Set Y) (i : ι), IsOpen V ∧ π k x ∈ V ∧
      π k ⁻¹' V ⊆ U i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hU i)
    have hxO : x.1 ∈ O := by
      change x ∈ Subtype.val ⁻¹' O
      rwa [hOU]
    obtain ⟨J, u, hu, huO⟩ := isOpen_pi_iff.1 hO x.1 hxO
    let k := J.sup id
    refine ⟨k, ⋂ j ∈ J, g^[k - j] ⁻¹' u j, i,
      isOpen_biInter_finset fun j hj => (hu j hj).1.preimage (hg.iterate _),
      mem_iInter₂.2 fun j hj => ?_, fun y hy => ?_⟩
    · have hjk : j + (k - j) = k := Nat.add_sub_of_le (Finset.le_sup (f := id) hj)
      have h1 := hπg j (k - j) x
      rw [hjk] at h1
      change g^[k - j] (π k x) ∈ u j
      rw [h1]
      exact (hu j hj).2
    · rw [← hOU]
      refine huO fun j hj => ?_
      have hjk : j + (k - j) = k := Nat.add_sub_of_le (Finset.le_sup (f := id) hj)
      have h1 := hπg j (k - j) y
      rw [hjk] at h1
      have h2 : g^[k - j] (π k y) ∈ u j := mem_iInter₂.1 hy j hj
      rwa [h1] at h2
  choose k V i hV hxV hVU using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => π (k x) ⁻¹' V x)
    (fun x => (hV x).preimage (hπ _)) fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  let l := s.sup k
  have hl (x) (hx : x ∈ s) : k x + (l - k x) = l := Nat.add_sub_of_le (Finset.le_sup hx)
  -- the corresponding covering of the `l`-th factor
  let 𝒪 : Option s → Set Y := fun o => o.elim (range (π l))ᶜ fun x => g^[l - k x] ⁻¹' V x
  have h𝒪 (o) : IsOpen (𝒪 o) := by
    cases o with
    | none => exact (isCompact_range (hπ l)).isClosed.isOpen_compl
    | some x => exact (hV x).preimage (hg.iterate _)
  have h𝒪c : ⋃ o, 𝒪 o = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ range (π l)
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hs (mem_univ z))
      refine mem_iUnion.2 ⟨some ⟨x, hx⟩, ?_⟩
      have h1 := hπg (k x) (l - k x) z
      rw [hl x hx] at h1
      change g^[l - k x] (π l z) ∈ V x
      rwa [h1]
    · exact mem_iUnion.2 ⟨none, hy⟩
  obtain ⟨κ, hκ, W, hW, hWc, hWr, hWo⟩ := hY.exists_refinement 𝒪 h𝒪 h𝒪c
  let κ' := {j : κ // (π l ⁻¹' W j).Nonempty}
  refine ⟨κ', inferInstance, fun j => π l ⁻¹' W j.1, fun j => (hW j).preimage (hπ l),
    eq_univ_of_forall fun x => ?_, fun j => ?_, fun x => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hWc.ge (mem_univ (π l x)))
    exact mem_iUnion.2 ⟨⟨j, x, hj⟩, hj⟩
  · obtain ⟨o, ho⟩ := hWr j.1
    cases o with
    | none =>
      obtain ⟨x, hx⟩ := j.2
      exact (ho hx ⟨x, rfl⟩).elim
    | some x =>
      refine ⟨i x, fun z hz => hVU x ?_⟩
      have h1 := hπg (k x) (l - k x) z
      rw [hl x x.2] at h1
      have h2 : g^[l - k x] (π l z) ∈ V x := ho hz
      rwa [h1] at h2
  · refine le_trans ?_ (hWo (π l x))
    exact encard_le_encard_of_injOn (f := Subtype.val) (fun _ hj => hj)
      Subtype.val_injective.injOn

end Limit

namespace Cech

section Relative

variable {Q : Type} [TopologicalSpace Q] [T2Space Q] [ParacompactSpace Q]

/-- **Vanishing of the relative cohomology of a closed set with suitable deformations**: if for each
neighborhood `N` of `X` the identity of `Q` is homotopic to a map into `N` by a homotopy which maps
`X` into `N`, then `Ȟⁿ(Q, X; M) = 0`. -/
theorem subsingleton_cohomology_of_forall_homotopy {X : Set Q}
    (h : ∀ N ∈ 𝓝ˢ X, ∃ (f : C(Q, Q)) (F : (ContinuousMap.id Q).Homotopy f),
      (∀ x, f x ∈ N) ∧ ∀ (t : I), ∀ x ∈ X, F (t, x) ∈ N) (M : ModuleCat.{0} ℤ) (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} Q X M n) := by
  suffices h0 : ∀ x : cohomology PUnit.{1} Q X M n, x = 0 from
    ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  intro x
  obtain ⟨N, hN, y, rfl⟩ := (tautSystem_id X).exists_restrictMap_eq M n x
  obtain ⟨f, F, hf, hF⟩ := h N hN.2
  have hXN : X ⊆ N := subset_of_mem_nhdsSet hN.2
  have h1 := cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := n) F hF
    (A := X) (B := N) hXN (fun x _ => hf x)
  have h2 := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := (id : Q → Q)) (g := f) (A := X) (B := univ) (C := N) continuous_id (fun _ _ => rfl)
    f.continuous (fun _ _ => rfl) f.continuous (fun _ _ => rfl) (subset_univ _)
    (fun x _ => hf x) (fun x _ => hf x)
  have h3 := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (X := Q) rfl .rel M n
  have h4 := (cohomologyMap_id_eq_restrict (M := M) (n := n) hXN).symm.trans (h1.trans h2)
  refine (congrArg (fun φ => φ.hom y) h4).trans ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

/-- **A closed subset `X ≠ ∅` of a contractible space `Q` with `Ȟ*(Q, X) = 0` is acyclic.** -/
theorem isAcyclic_of_subsingleton_cohomology [ContractibleSpace Q] {X : Set Q} (hX : IsClosed X)
    (hne : X.Nonempty)
    (h : ∀ n, Subsingleton (cohomology PUnit.{1} Q X intCoeff.{0} n)) : IsAcyclic X := by
  have : Nonempty X := hne.to_subtype
  have hQ := isAcyclic_of_contractibleSpace (X := Q)
  refine ⟨this, fun n => ?_⟩
  have hb : Function.Bijective (cohomologyRestriction X intCoeff.{0} n).hom := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      obtain ⟨x, rfl⟩ := ((exact_closedPair₁ X intCoeff.{0} n hX) c).1 hc
      have := h n
      rw [Subsingleton.elim x 0, map_zero]
    · intro c
      have := h (n + 1)
      exact ((exact_closedPair₂ X intCoeff.{0} n hX) c).1 (Subsingleton.elim _ _)
  have hcomp : pointCohomologyMap Q intCoeff.{0} n ≫ cohomologyRestriction X intCoeff.{0} n =
      pointCohomologyMap X intCoeff.{0} n :=
    (cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := intCoeff.{0}) (n := n)
      (f := (Subtype.val : X → Q)) (g := fun _ : Q => PUnit.unit.{1})
      continuous_subtype_val (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
      continuous_const (fun _ _ => rfl) (empty_subset _) (empty_subset _)
      (empty_subset _)).symm
  have : IsIso (cohomologyRestriction X intCoeff.{0} n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have := hQ.2 n
  rw [← hcomp]
  infer_instance

end Relative

section Convex

/-- The space of sequences in a contractible space is contractible. -/
theorem contractibleSpace_sequences (D : Type*) [TopologicalSpace D] [ContractibleSpace D] :
    ContractibleSpace (ℕ → D) := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic D
  exact (contractible_iff_id_nullhomotopic _).2 ⟨fun _ => c, ⟨
    { toFun := fun p i => H (p.1, p.2 i)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => funext fun i => H.map_zero_left (x i)
      map_one_left := fun x => funext fun i => H.map_one_left (x i) }⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The inverse limit of a self-map of a compact convex set is acyclic.** -/
theorem isAcyclic_inverseLimit_of_convex {D : Set E} (hD : Convex ℝ D) [CompactSpace D]
    [Nonempty D] (g : C(D, D)) : IsAcyclic (inverseLimit g) := by
  have : ContractibleSpace D := hD.contractibleSpace (nonempty_coe_sort.1 ‹_›)
  have := contractibleSpace_sequences D
  refine isAcyclic_of_subsingleton_cohomology (isClosed_inverseLimit g.continuous)
    (nonempty_inverseLimit g.continuous) fun n =>
      subsingleton_cohomology_of_forall_homotopy (fun N hN => ?_) _ n
  obtain ⟨k, hk⟩ := exists_partialLimit_subset g.continuous hN
  have hc := continuous_shiftFrom g.continuous k
  -- the straight lines from `x` to `shiftFrom g k x`
  let F (p : I × (ℕ → D)) (i : ℕ) : D :=
    ⟨AffineMap.lineMap (p.2 i : E) ((shiftFrom g k p.2 i : D) : E) (p.1 : ℝ),
      hD.lineMap_mem (p.2 i).2 (shiftFrom g k p.2 i).2 p.1.2⟩
  have hF : Continuous F := by
    refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : I × (ℕ → D) => (p.2 i : E) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    have h2 : Continuous fun p : I × (ℕ → D) => ((shiftFrom g k p.2 i : D) : E) :=
      continuous_subtype_val.comp ((continuous_apply i).comp (hc.comp continuous_snd))
    exact h1.lineMap h2 (continuous_subtype_val.comp continuous_fst)
  refine ⟨⟨shiftFrom g k, hc⟩,
    { toFun := F
      continuous_toFun := hF
      map_zero_left := fun x => funext fun i => Subtype.ext (AffineMap.lineMap_apply_zero _ _)
      map_one_left := fun x => funext fun i => Subtype.ext (AffineMap.lineMap_apply_one _ _) },
    fun x => hk (shiftFrom_mem g k x), fun t x hx => ?_⟩
  have h1 : F (t, x) = x := funext fun i => Subtype.ext (by
    change AffineMap.lineMap (x i : E) ((shiftFrom g k x i : D) : E) (t : ℝ) = (x i : E)
    rw [shiftFrom_of_mem hx, AffineMap.lineMap_same_apply])
  change F (t, x) ∈ N
  rw [h1]
  exact subset_of_mem_nhdsSet hN hx

/-- **The inverse limit of a self-map of a sphere which is homotopic to a constant is acyclic**
(Bredon, *Introduction to Compact Transformation Groups*, p. 60). -/
theorem isAcyclic_inverseLimit_sphere [FiniteDimensional ℝ E]
    (h : C(sphere (0 : E) 1, sphere (0 : E) 1)) (hh : h.Nullhomotopic) :
    IsAcyclic (inverseLimit h) := by
  obtain ⟨g, hg⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall h).1 hh
  let j : C(sphere (0 : E) 1, closedBall (0 : E) 1) :=
    ⟨inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  have hgj (y) : g (j y) = h y := hg y
  have : Nonempty (closedBall (0 : E) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have := FiniteDimensional.proper_real E
  refine (isAcyclic_inverseLimit_of_convex (convex_closedBall (0 : E) 1) (j.comp g)).of_homeomorph
    { toFun := fun x => ⟨fun i => g (x.1 (i + 1)), fun i =>
        (congrArg g (x.2 (i + 1))).trans (hgj _)⟩
      invFun := fun x => ⟨fun i => j (x.1 i), fun i =>
        congrArg j ((x.2 i).trans (hgj _).symm)⟩
      left_inv := fun x => Subtype.ext (funext fun i => (x.2 i).symm)
      right_inv := fun x => Subtype.ext (funext fun i => (hgj _).trans (x.2 i).symm)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => g.continuous.comp
        ((continuous_apply (i + 1)).comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => j.continuous.comp
        ((continuous_apply i).comp continuous_subtype_val)) _ }

end Convex

end Cech

end TopComb
