module

public import TopComb.SphereGraphs.TwoPointLines
public import TopComb.OrientedMatroid.InvolutionCircuits
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Orientable matroids of rank three, and points in affine spaces

* `TopComb.IsOrientableMatroid N`: the matroid `N` is the underlying matroid of an oriented matroid.
* `TopComb.isOrientableMatroid_iff`: the same in terms of the oriented matroids `(E, *, 𝒞)` with an
  involution on the ground set.
* `TopComb.IsOrientableMatroid.three_le_ncard_lines_two`: a simple orientable matroid of rank three
  on a finite set has at least three lines with exactly two points.
* `TopComb.IsOrientableMatroid.exists_isFlat_monochromatic`: if its points have two colours, then
  there is a line whose points have the same colour.
* `TopComb.sylvester_gallai`: **the Sylvester–Gallai theorem**. Let `S` be a finite set of points in
  an affine space over an ordered field, not all on a line. Then some line contains exactly two
  points of `S`.
* `TopComb.exists_monochromatic_line`: if the points of `S` have two colours, then some line
  through two points of `S` contains only points of `S` of the same colour.

A matroid is simple if every circuit has at least three elements; the lines are the flats of rank
two. The Fano plane shows that orientability is needed. The Sylvester–Gallai theorem was conjectured
by J. J. Sylvester (1893); the first published proof is that of E. Melchior (1940), and T. Gallai
found one in 1933. The statement on two colours is due to T. S. Motzkin, M. O. Rabin and
G. D. Chakerian.
-/

@[expose] public section

namespace TopComb

open Set SignVector

namespace OrientedMatroid

variable {E : Type*} [Finite E] {M : OrientedMatroid E}

/-- In a simple oriented matroid the points of a set are its elements. -/
theorem numPoints_eq_ncard (h0 : ∀ e, ¬M.toMatroid.IsLoop e)
    (h1 : ∀ e, M.toMatroid.closure {e} = {e}) (L : Set E) : M.numPoints L = L.ncard := by
  rw [numPoints, ← ncard_image_of_injective L singleton_injective]
  congr 1
  ext P
  constructor
  · rintro ⟨⟨hP, hP1⟩, hPL⟩
    obtain ⟨e, he⟩ : P.Nonempty := by
      by_contra h
      have h2 := M.coe_rk ∅
      rw [← not_nonempty_iff_eq_empty.1 h, hP1, not_nonempty_iff_eq_empty.1 h,
        Matroid.eRk_empty] at h2
      norm_num at h2
    obtain ⟨X, hX, rfl⟩ := isFlat_toMatroid_iff.1 hP
    obtain ⟨Y, hY, hY'⟩ := M.exists_zeros_eq_closure {e}
    rw [h1] at hY'
    refine ⟨e, hPL he, ?_⟩
    by_contra h2
    have h3 := rk_zeros_lt (B := zeros X) hY (hY' ▸ (singleton_subset_iff.2 he).ssubset_of_ne h2)
    rw [hY', hP1, rk_singleton (h0 e)] at h3
    omega
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨Matroid.isFlat_iff_closure_eq.2 (h1 e), rk_singleton (h0 e)⟩, singleton_subset_iff.2 he⟩

/-- **At least three lines with exactly two points** in a simple oriented matroid of rank three. -/
theorem three_le_ncard_lines_two (hM : M.rank = 3) (h0 : ∀ e, ¬M.toMatroid.IsLoop e)
    (h1 : ∀ e, M.toMatroid.closure {e} = {e}) : 3 ≤ {L | M.IsLine L ∧ L.ncard = 2}.ncard := by
  classical
  refine (three_le_card_lines_two hM).trans_eq ?_
  rw [← ncard_coe_finset]
  congr 1
  ext L
  simp [numPoints_eq_ncard h0 h1]

end OrientedMatroid

variable {α : Type*}

/-- **Orientable matroids**: `N` is the underlying matroid of an oriented matroid on its ground
set. -/
def IsOrientableMatroid (N : Matroid α) : Prop :=
  ∃ M : OrientedMatroid N.E, ∃ _ : Finite N.E, M.toMatroid = N.restrictSubtype N.E

/-- The underlying matroid of an oriented matroid is orientable. -/
theorem OrientedMatroid.isOrientableMatroid_toMatroid [Finite α] (M : OrientedMatroid α) :
    IsOrientableMatroid M.toMatroid := by
  refine ⟨M.restrict Subtype.val, inferInstance, ?_⟩
  rw [toMatroid_restrict, Matroid.restrictSubtype, Matroid.restrict_ground_eq_self]

/-- The underlying matroid of the oriented matroid `(I × ℤˣ, *, 𝒞)` of `M` is that of `M`. -/
theorem InvolutionOrientedMatroid.exists_underlying_ofOrientedMatroid {I : Type*} [Finite I]
    (M : OrientedMatroid I) :
    ∃ φ : I ≃ (ofOrientedMatroid M).Pair,
      M.toMatroid = (ofOrientedMatroid M).underlying.comap φ := by
  let O := ofOrientedMatroid M
  have hu : ∀ u v : ℤˣ, u = v ∨ u = -v := by decide
  have hpair : ∀ p : I × ℤˣ, O.pair p = O.pair (p.1, 1) := fun p => by
    refine O.pair_eq_iff.2 ((hu 1 p.2).imp (fun h => Prod.ext rfl h) fun h => Prod.ext rfl h)
  let φ : I ≃ O.Pair := Equiv.ofBijective (fun i => O.pair (i, 1)) ⟨fun i j h => by
    rcases O.pair_eq_iff.1 h with h | h
    · exact (congrArg Prod.fst h).symm
    · exact (congrArg Prod.fst h).symm, fun P => by
    obtain ⟨p, rfl⟩ := O.pair_surjective P
    exact ⟨p.1, (hpair p).symm⟩⟩
  have hex : ∀ a : SignType, a ≠ 0 → ∃ u : ℤˣ, a = SignType.sign (u : ℤ) := by decide
  have hne : ∀ u : ℤˣ, SignType.sign (u : ℤ) ≠ 0 := by decide
  have himg : ∀ X : I → SignType, O.pair '' graphSet X = φ '' (zeros X)ᶜ := by
    intro X
    ext P
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, fun h => hne p.2 ((hp : X p.1 = _).symm.trans h), (hpair p).symm⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, hu⟩ := hex _ hi
      exact ⟨(i, u), hu, hpair _⟩
  refine ⟨φ, Matroid.ext_indep ?_ fun A _ => ?_⟩
  · rw [OrientedMatroid.ground_toMatroid, Matroid.comap_ground_eq, O.ground_underlying,
      preimage_univ]
  · rw [Matroid.comap_indep_iff, and_iff_left φ.injective.injOn,
      Matroid.indep_iff_forall_subset_not_isCircuit (by simp),
      Matroid.indep_iff_forall_subset_not_isCircuit (by rw [O.ground_underlying]; simp)]
    constructor
    · intro h C hCA hC
      obtain ⟨_, ⟨X, hX, rfl⟩, rfl⟩ := O.isCircuit_underlying_iff.1 hC
      rw [himg, image_subset_image_iff φ.injective] at hCA
      exact h _ hCA (OrientedMatroid.isCircuit_toMatroid_iff.2 ⟨X, hX, rfl⟩)
    · intro h C hCA hC
      obtain ⟨X, hX, rfl⟩ := OrientedMatroid.isCircuit_toMatroid_iff.1 hC
      refine h _ (image_mono hCA) ?_
      rw [← himg]
      exact O.isCircuit_underlying_iff.2 ⟨_, ⟨X, hX, rfl⟩, rfl⟩

/-- **Orientable matroids in terms of oriented matroids `(E, *, 𝒞)`**: a matroid is orientable if
and only if it is isomorphic to the underlying matroid, on the set of the pairs `{x, x*}`, of an
oriented matroid with an involution `*` on a finite ground set. -/
theorem isOrientableMatroid_iff.{u} {α : Type u} {N : Matroid α} : IsOrientableMatroid N ↔
    ∃ (E : Type u) (_ : Finite E) (O : InvolutionOrientedMatroid E) (φ : N.E ≃ O.Pair),
      N.restrictSubtype N.E = O.underlying.comap φ := by
  constructor
  · rintro ⟨M, hf, hM⟩
    obtain ⟨φ, hφ⟩ := InvolutionOrientedMatroid.exists_underlying_ofOrientedMatroid M
    exact ⟨N.E × ℤˣ, inferInstance, _, φ, hM ▸ hφ⟩
  · rintro ⟨E, hE, O, φ, h⟩
    have hf : Finite N.E := Finite.of_equiv _ φ.symm
    exact ⟨O.toOrientedMatroid.restrict φ, hf, by
      rw [OrientedMatroid.toMatroid_restrict, h]; rfl⟩

namespace IsOrientableMatroid

variable {N : Matroid α}

/-- The lines of an orientable matroid of rank three, in terms of an oriented matroid. -/
private theorem transfer (h : IsOrientableMatroid N) (hr : N.eRank = 3) :
    ∃ (_ : Finite N.E) (M : OrientedMatroid N.E), M.rank = 3 ∧
      (∀ e, M.toMatroid.IsLoop e ↔ N.IsLoop e.1) ∧
      (∀ X, M.toMatroid.closure X = Subtype.val ⁻¹' N.closure (Subtype.val '' X)) ∧
      ∀ L, M.IsLine L → N.IsFlat (Subtype.val '' L) ∧ N.eRk (Subtype.val '' L) = 2 := by
  obtain ⟨M, hf, hM⟩ := h
  have hcl : ∀ X, M.toMatroid.closure X = Subtype.val ⁻¹' N.closure (Subtype.val '' X) := by
    intro X
    rw [hM, Matroid.restrictSubtype, Matroid.restrict_ground_eq_self, Matroid.comap_closure_eq]
  have hrk : ∀ X, M.toMatroid.eRk X = N.eRk (Subtype.val '' X) := by
    intro X
    obtain ⟨I, hI⟩ := M.toMatroid.exists_isBasis' X
    rw [hI.eRk_eq_encard]
    rw [hM, Matroid.restrictSubtype, Matroid.restrict_ground_eq_self, Matroid.comap_isBasis'_iff]
      at hI
    rw [hI.1.eRk_eq_encard, hI.2.1.encard_image]
  refine ⟨hf, M, ?_, fun e => ?_, hcl, fun L hL => ⟨?_, ?_⟩⟩
  · have h1 := M.coe_rk univ
    rw [M.rk_univ, hrk, image_univ, Subtype.range_val, ← Matroid.eRank_def, hr] at h1
    exact_mod_cast h1
  · rw [Matroid.isLoop_iff, ← Matroid.closure_empty, hcl, image_empty, Matroid.closure_empty]
    rfl
  · have h1 := Matroid.isFlat_iff_closure_eq.1 hL.1
    rw [hcl] at h1
    rw [Matroid.isFlat_iff_closure_eq]
    nth_rw 2 [← h1]
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (N.closure_subset_ground _)]
  · rw [← hrk, ← M.coe_rk, hL.2]
    rfl

private theorem not_isLoop_of_simple (hs : ∀ C, N.IsCircuit C → 3 ≤ C.ncard) (e : α) :
    ¬N.IsLoop e := fun h => by
  have := hs _ (Matroid.singleton_isCircuit.2 h)
  rw [ncard_singleton] at this
  omega

private theorem eq_of_mem_closure_of_simple (hs : ∀ C, N.IsCircuit C → 3 ≤ C.ncard) {e f : α}
    (h : f ∈ N.closure {e}) : f = e := by
  by_contra hne
  obtain ⟨C, hC, hC', -⟩ := Matroid.exists_isCircuit_of_mem_closure h hne
  have h1 := hs C hC'
  have h2 := (ncard_le_ncard hC).trans (ncard_insert_le f {e})
  rw [ncard_singleton] at h2
  omega

/-- **Two-point lines.** A simple orientable matroid of rank three has at least three lines with
exactly two points. -/
theorem three_le_ncard_lines_two (h : IsOrientableMatroid N) (hr : N.eRank = 3)
    (hs : ∀ C, N.IsCircuit C → 3 ≤ C.ncard) :
    3 ≤ {L | N.IsFlat L ∧ N.eRk L = 2 ∧ L.ncard = 2}.ncard := by
  obtain ⟨hf, M, hM, hl, hcl, hL⟩ := transfer h hr
  refine (M.three_le_ncard_lines_two hM (fun e he => not_isLoop_of_simple hs _ ((hl e).1 he))
    fun e => ?_).trans ?_
  · refine Subset.antisymm (fun f hf' => ?_) (M.toMatroid.subset_closure _ (by simp))
    rw [hcl, image_singleton] at hf'
    exact Subtype.ext (eq_of_mem_closure_of_simple hs hf')
  · rw [← ncard_image_of_injective _ Subtype.val_injective.image_injective]
    refine ncard_le_ncard ?_ ((finite_coe_iff.1 hf).finite_subsets.subset
      fun L hL => hL.1.subset_ground)
    rintro _ ⟨L, ⟨h1, h2⟩, rfl⟩
    exact ⟨(hL L h1).1, (hL L h1).2, by rw [ncard_image_of_injective _ Subtype.val_injective, h2]⟩

/-- **Monochromatic lines.** If the points of a simple orientable matroid of rank three have two
colours, then all points of some line have the same colour. -/
theorem exists_isFlat_monochromatic (h : IsOrientableMatroid N) (hr : N.eRank = 3)
    (hs : ∀ C, N.IsCircuit C → 3 ≤ C.ncard) (c : α → Bool) :
    ∃ L, N.IsFlat L ∧ N.eRk L = 2 ∧ ∀ e ∈ L, ∀ f ∈ L, c e = c f := by
  obtain ⟨hf, M, hM, hl, hcl, hL⟩ := transfer h hr
  have hl' : ∀ e, ¬M.toMatroid.IsLoop e := fun e he => not_isLoop_of_simple hs _ ((hl e).1 he)
  obtain ⟨L, h1, h2⟩ := M.exists_isLine_monochromatic hM (fun e => c e.1) fun e f _ hef => by
    rw [hcl, image_singleton] at hef
    exact congrArg c (eq_of_mem_closure_of_simple hs hef)
  refine ⟨_, (hL L h1).1, (hL L h1).2, ?_⟩
  rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf', rfl⟩
  exact h2 e he f hf' (hl' e) (hl' f)

end IsOrientableMatroid

/-! ### Points in an affine space -/

section Affine

variable {K V P : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V P]

variable (K) in
/-- The vector `(p - o, 1)` of a point `p`. -/
private def liftPoint (o p : P) : V × K := (p -ᵥ o, 1)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mem_line_iff (o p q x : P) :
    x ∈ line[K, p, q] ↔ liftPoint K o x ∈ Submodule.span K {liftPoint K o p, liftPoint K o q} := by
  rw [Submodule.mem_span_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨1 - r, r, Prod.ext ?_ (by simp [liftPoint])⟩
    simp only [liftPoint, Prod.fst_add, Prod.smul_fst, AffineMap.lineMap_apply, vadd_vsub_assoc]
    rw [← vsub_sub_vsub_cancel_right q p o]
    module
  · rintro ⟨a, b, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [liftPoint, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      mul_one] at h1 h2
    refine ⟨b, ?_⟩
    rw [AffineMap.lineMap_apply, ← vsub_left_cancel_iff (p := o), vadd_vsub_assoc, ← h1,
      ← vsub_sub_vsub_cancel_right q p o, eq_sub_of_add_eq h2]
    module

/-- The oriented matroid of a finite set of points that contains an affine basis `p, q, r` of a
plane: the part in the plane is simple of rank three, and the lines through two points are the
flats of rank two. -/
private theorem exists_orientedMatroid {S : Set P} (hS : S.Finite) (h : ¬Collinear K S) :
    ∃ (T : Set P) (_ : Finite T) (M : OrientedMatroid T), T ⊆ S ∧ M.rank = 3 ∧
      (∀ e, ¬M.toMatroid.IsLoop e) ∧ (∀ e, M.toMatroid.closure {e} = {e}) ∧
      ∀ a b : T, ∀ x ∈ S, x ∈ line[K, a.1, b.1] →
        ∃ hx : x ∈ T, (⟨x, hx⟩ : T) ∈ M.toMatroid.closure {a, b} := by
  classical
  -- three points that are not on a line
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpqr⟩ : ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧
      r ∉ line[K, p, q] := by
    by_contra! hcon
    obtain ⟨p, hp⟩ : S.Nonempty := nonempty_iff_ne_empty.2 fun h0 => h (h0 ▸ collinear_empty K P)
    obtain ⟨q, hq, hpq⟩ : ∃ q ∈ S, p ≠ q := by
      by_contra! h1
      exact h ((collinear_singleton K p).subset fun x hx => (h1 x hx).symm)
    exact h ((collinear_iff_of_mem hp).2 (by
      refine ⟨q -ᵥ p, fun x hx => ?_⟩
      obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 (hcon p hp q hq x hx hpq)
      exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩))
  let W := Submodule.span K {liftPoint K p p, liftPoint K p q, liftPoint K p r}
  let T : Set P := {x ∈ S | liftPoint K p x ∈ W}
  have hT : Finite T := (hS.subset (sep_subset _ _)).to_subtype
  let v : T → V × K := fun x => liftPoint K p x.1
  let M := OrientedMatroid.ofVectors K v
  have hsub : ∀ x ∈ ({liftPoint K p p, liftPoint K p q, liftPoint K p r} : Set (V × K)), x ∈ W :=
    fun x hx => Submodule.subset_span hx
  let p' : T := ⟨p, hp, hsub _ (by simp)⟩
  let q' : T := ⟨q, hq, hsub _ (by simp)⟩
  let r' : T := ⟨r, hr, hsub _ (by simp)⟩
  have hv0 : ∀ x, v x ≠ 0 := fun x h0 => one_ne_zero (congrArg Prod.snd h0)
  have hpair : ∀ x y : T, x ≠ y → LinearIndepOn K v {y, x} := fun x y hxy => by
    refine LinearIndepOn.insert (LinearIndepOn.singleton (hv0 x)) fun h1 => hxy ?_
    rw [image_singleton, Submodule.mem_span_singleton] at h1
    obtain ⟨a, ha⟩ := h1
    have h2 : a = 1 := by simpa [v, liftPoint] using congrArg Prod.snd ha
    have h3 := congrArg Prod.fst ha
    simp only [h2, one_smul, v, liftPoint] at h3
    exact Subtype.ext (vsub_left_cancel h3)
  have hclos : ∀ (A : Set T) (x : T), v x ∈ Submodule.span K (v '' A) →
      x ∈ M.toMatroid.closure A := fun A x hx => by
    rw [OrientedMatroid.mem_closure_toMatroid]
    intro X hX hA
    obtain ⟨f, hf⟩ := OrientedMatroid.mem_covectors_ofVectors.1 hX
    have h1 : Submodule.span K (v '' A) ≤ LinearMap.ker f := Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact sign_eq_zero_iff.1 ((hf a).trans (hA a ha)))
    rw [← hf x, sign_eq_zero_iff]
    exact h1 hx
  have hbase : M.toMatroid.Indep {r', q', p'} := by
    refine OrientedMatroid.indep_toMatroid_ofVectors.2 (LinearIndepOn.insert (hpair p' q' fun h =>
      hpq (congrArg Subtype.val h)) fun h1 => hpqr ?_)
    rw [mem_line_iff p]
    rwa [image_pair, pair_comm] at h1
  refine ⟨T, hT, M, sep_subset _ _, ?_, fun x hx => ?_, fun x => ?_, fun a b x hx hx' => ?_⟩
  · have h1 : M.toMatroid.closure {r', q', p'} = univ := eq_univ_of_forall fun x => hclos _ x (by
      rw [image_insert_eq, image_pair, insert_comm, pair_comm, insert_comm]
      exact x.2.2)
    have h2 := M.coe_rk univ
    rw [M.rk_univ, ← h1, Matroid.eRk_closure_eq, hbase.eRk_eq_encard,
      encard_insert_of_notMem (by
        rintro (h3 | h3)
        · exact hpqr ((show r = q from congrArg Subtype.val h3) ▸ right_mem_affineSpan_pair K p q)
        · exact hpqr ((show r = p from congrArg Subtype.val h3) ▸ left_mem_affineSpan_pair K p q)),
      encard_pair fun h3 => hpq (congrArg Subtype.val h3).symm] at h2
    exact_mod_cast h2
  · have h1 := OrientedMatroid.isLoop_toMatroid_iff.1 hx (fun y => SignType.sign (1 : K))
      (OrientedMatroid.mem_covectors_ofVectors.2 ⟨LinearMap.snd K V K, fun y => rfl⟩)
    simp at h1
  · refine Subset.antisymm (fun y hy => ?_) (M.toMatroid.subset_closure _ (by simp))
    by_contra hne
    have h1 := OrientedMatroid.indep_toMatroid_ofVectors.2 (hpair x y fun h => hne h.symm)
    refine h1.notMem_closure_sdiff_of_mem (mem_insert y _)
      (M.toMatroid.closure_subset_closure ?_ hy)
    rintro _ rfl
    exact ⟨by simp, fun h => hne h.symm⟩
  · rw [mem_line_iff p] at hx'
    have hxT : x ∈ T := ⟨hx, Submodule.span_le.2 (insert_subset a.2.2
      (singleton_subset_iff.2 b.2.2)) hx'⟩
    exact ⟨hxT, hclos _ _ (by rwa [image_pair])⟩

/-- **The Sylvester–Gallai theorem** over an ordered field. Let `S` be a finite set of points in an
affine space that are not all on a line. Then there are two points of `S` such that the line through
them contains no other points of `S`. -/
theorem sylvester_gallai {S : Set P} (hS : S.Finite) (h : ¬Collinear K S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ x ∈ S, x ∈ line[K, p, q] → x = p ∨ x = q := by
  obtain ⟨T, hT, M, hTS, hM, h0, h1, h2⟩ := exists_orientedMatroid hS h
  have h3 := M.three_le_ncard_lines_two hM h0 h1
  obtain ⟨L, hL, hL2⟩ := nonempty_of_ncard_ne_zero (by omega :
    {L | M.IsLine L ∧ L.ncard = 2}.ncard ≠ 0)
  obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.1 hL2
  refine ⟨a, hTS a.2, b, hTS b.2, fun h => hab (Subtype.ext h), fun x hx hx' => ?_⟩
  obtain ⟨hxT, h4⟩ := h2 a b x hx hx'
  rw [hL.1.closure] at h4
  exact h4.imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- **Monochromatic lines** over an ordered field. Let `S` be a finite set of points in an affine
space that are not all on a line, and let the points have two colours. Then there are two points of
`S` such that all points of `S` on the line through them have the same colour. -/
theorem exists_monochromatic_line {S : Set P} (hS : S.Finite) (h : ¬Collinear K S)
    (c : P → Bool) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ x ∈ S, x ∈ line[K, p, q] → c x = c p := by
  obtain ⟨T, hT, M, hTS, hM, h0, h1, h2⟩ := exists_orientedMatroid hS h
  obtain ⟨L, hL, hL2⟩ := M.exists_isLine_monochromatic hM (fun e => c e.1) fun e f _ hef => by
    rw [h1, mem_singleton_iff] at hef
    rw [hef]
  have h3 := M.numPoints_eq_ncard h0 h1 L ▸ M.two_le_numPoints hM hL
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard (toFinite L)).1 h3
  refine ⟨a, hTS a.2, b, hTS b.2, fun h => hab (Subtype.ext h), fun x hx hx' => ?_⟩
  obtain ⟨hxT, h4⟩ := h2 a b x hx hx'
  have h5 := hL.1.closure ▸ M.toMatroid.closure_subset_closure (insert_subset ha
    (singleton_subset_iff.2 hb)) h4
  exact hL2 ⟨x, hxT⟩ h5 a ha (h0 _) (h0 _)

end Affine

end TopComb
