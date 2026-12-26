module

public import TopComb.OrdinaryPoints.OrientableMatroids

/-!
# The number of lines through exactly two points of a finite set in a plane

Let `S` be a finite set of `n` points in an affine space over an ordered field, that are in a plane
but not on a line. A line is ordinary if it contains exactly two points of `S`.

* `OrdinaryPoints.exists_orientedMatroid`: a simple oriented matroid of rank three on `S` whose
  lines with two points are the ordinary lines.
* `TopComb.kelly_moser`: there are at least `3 n / 7` ordinary lines.
* `TopComb.csima_sawyer`: there are at least `6 n / 13` ordinary lines, unless `n = 7`.

## References

* L. M. Kelly, W. O. J. Moser, *On the number of ordinary lines determined by n points*, 1958.
* J. Csima, E. T. Sawyer, *There exist 6n/13 ordinary points*, 1993.
-/

@[expose] public section

namespace TopComb

open Set SignVector OrdinaryPoints

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

namespace OrdinaryPoints

variable (K) in
/-- The ordinary lines of a set `S` of points: the lines that contain exactly two points of `S`. -/
def ordinaryLines (S : Set P) : Set (AffineSubspace K P) :=
  {L | Module.finrank K L.direction = 1 ∧ ((L : Set P) ∩ S).ncard = 2}

theorem finrank_direction_pair {p q : P} (h : p ≠ q) :
    Module.finrank K (line[K, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair_rev]
  exact finrank_span_singleton (vsub_ne_zero.2 h.symm)

/-- An ordinary line is the line through its two points. -/
theorem mem_ordinaryLines_iff {S : Set P} {L : AffineSubspace K P} : L ∈ ordinaryLines K S ↔
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = line[K, p, q] ∧ ∀ x ∈ S, x ∈ L → x = p ∨ x = q := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨p, q, hpq, h3⟩ := ncard_eq_two.1 h2
    have hp : p ∈ (L : Set P) ∩ S := h3 ▸ mem_insert p _
    have hq : q ∈ (L : Set P) ∩ S := h3 ▸ mem_insert_of_mem p rfl
    refine ⟨p, hp.2, q, hq.2, hpq, ?_, fun x hx hxL => ?_⟩
    · have h4 : line[K, p, q] ≤ L := affineSpan_le.2 (insert_subset hp.1
        (singleton_subset_iff.2 hq.1))
      have : FiniteDimensional K L.direction := Module.finite_of_finrank_pos (by omega)
      refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
        ⟨p, left_mem_affineSpan_pair K p q⟩ h4).symm
      exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h4)
        ((finrank_direction_pair hpq).trans h1.symm)
    · have h4 : x ∈ (L : Set P) ∩ S := ⟨hxL, hx⟩
      simpa [h3] using h4
  · rintro ⟨p, hp, q, hq, hpq, rfl, h⟩
    refine ⟨finrank_direction_pair hpq, ncard_eq_two.2 ⟨p, q, hpq, Subset.antisymm
      (fun x hx => h x hx.2 hx.1) (insert_subset ⟨left_mem_affineSpan_pair K p q, hp⟩
        (singleton_subset_iff.2 ⟨right_mem_affineSpan_pair K p q, hq⟩))⟩⟩

variable (K) in
/-- The vector `(p - o, 1)` of a point `p`. -/
private def liftPoint (o p : P) : V × K := (p -ᵥ o, 1)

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

/-- Three points of a set that is not on a line. -/
private theorem exists_not_collinear {S : Set P} (h : ¬Collinear K S) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ r ∉ line[K, p, q] := by
  by_contra! hcon
  obtain ⟨p, hp⟩ : S.Nonempty := nonempty_iff_ne_empty.2 fun h0 => h (h0 ▸ collinear_empty K P)
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ S, p ≠ q := by
    by_contra! h1
    exact h ((collinear_singleton K p).subset fun x hx => (h1 x hx).symm)
  refine h ((collinear_iff_of_mem hp).2 ⟨q -ᵥ p, fun x hx => ?_⟩)
  obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 (hcon p hp q hq x hx hpq)
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩

/-- In a plane every point is an affine combination of three points that are not on a line. -/
private theorem mem_span_triple {S : Set P} (hS : Coplanar K S) {p q r x : P} (hp : p ∈ S)
    (hq : q ∈ S) (hr : r ∈ S) (hx : x ∈ S) (hpq : p ≠ q) (h : r ∉ line[K, p, q]) :
    liftPoint K p x ∈
      Submodule.span K {liftPoint K p p, liftPoint K p q, liftPoint K p r} := by
  have := hS.finiteDimensional_vectorSpan
  have h1 : LinearIndepOn K id ({r -ᵥ p, q -ᵥ p} : Set V) := by
    refine LinearIndepOn.insert (LinearIndepOn.singleton (R := K) (v := id)
      (vsub_ne_zero.2 hpq.symm)) fun h2 => h ?_
    rw [image_id, Submodule.mem_span_singleton] at h2
    obtain ⟨a, ha⟩ := h2
    refine (mem_affineSpan_pair_iff_exists_lineMap_eq).2 ⟨a, ?_⟩
    rw [AffineMap.lineMap_apply, ha]
    exact vsub_vadd r p
  have h2 : Submodule.span K ({r -ᵥ p, q -ᵥ p} : Set V) = vectorSpan K S := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (insert_subset
      (vsub_mem_vectorSpan K hr hp) (singleton_subset_iff.2 (vsub_mem_vectorSpan K hq hp)))) ?_
    refine (coplanar_iff_finrank_le_two.1 hS).trans_eq ?_
    classical
    have h3 := finrank_span_finset_eq_card (s := {r -ᵥ p, q -ᵥ p}) (by simpa using h1)
    rw [Finset.coe_pair] at h3
    rw [h3, Finset.card_pair]
    intro h4
    exact h (vsub_left_cancel h4 ▸ right_mem_affineSpan_pair K p q)
  have h3 : x -ᵥ p ∈ Submodule.span K ({r -ᵥ p, q -ᵥ p} : Set V) :=
    h2 ▸ vsub_mem_vectorSpan K hx hp
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h3
  refine Submodule.mem_span_triple.2 ⟨1 - a - b, b, a, Prod.ext ?_ ?_⟩
  · simp only [liftPoint, Prod.fst_add, Prod.smul_fst, ← hab, vsub_self]
    module
  · simp [liftPoint]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The oriented matroid of a finite set of points in a plane.** It is simple, it has rank three
if the points are not on a line, and its lines with two points are the ordinary lines of the set. -/
theorem exists_orientedMatroid {S : Set P} [Finite S] (hS : Coplanar K S) (h : ¬Collinear K S) :
    ∃ M : OrientedMatroid S, M.rank = 3 ∧ (∀ e, ¬M.toMatroid.IsLoop e) ∧
      (∀ e, M.toMatroid.closure {e} = {e}) ∧
      {L | M.IsLine L ∧ L.ncard = 2}.ncard = (ordinaryLines K S).ncard := by
  classical
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpqr⟩ := exists_not_collinear h
  let v : S → V × K := fun x => liftPoint K p x.1
  let M := OrientedMatroid.ofVectors K v
  let p' : S := ⟨p, hp⟩
  let q' : S := ⟨q, hq⟩
  let r' : S := ⟨r, hr⟩
  have hv0 : ∀ x, v x ≠ 0 := fun x h0 => one_ne_zero (congrArg Prod.snd h0)
  have hpair : ∀ x y : S, x ≠ y → LinearIndepOn K v {y, x} := fun x y hxy => by
    refine LinearIndepOn.insert (LinearIndepOn.singleton (hv0 x)) fun h1 => hxy ?_
    rw [image_singleton, Submodule.mem_span_singleton] at h1
    obtain ⟨a, ha⟩ := h1
    have h2 : a = 1 := by simpa [v, liftPoint] using congrArg Prod.snd ha
    have h3 := congrArg Prod.fst ha
    simp only [h2, one_smul, v, liftPoint] at h3
    exact Subtype.ext (vsub_left_cancel h3)
  have hclos : ∀ (A : Set S) (x : S), v x ∈ Submodule.span K (v '' A) →
      x ∈ M.toMatroid.closure A := fun A x hx => by
    rw [OrientedMatroid.mem_closure_toMatroid]
    intro X hX hA
    obtain ⟨f, hf⟩ := OrientedMatroid.mem_covectors_ofVectors.1 hX
    have h1 : Submodule.span K (v '' A) ≤ LinearMap.ker f := Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact sign_eq_zero_iff.1 ((hf a).trans (hA a ha)))
    rw [← hf x, sign_eq_zero_iff]
    exact h1 hx
  -- the points on the line through two points
  have hline : ∀ a b x : S, a ≠ b →
      (x ∈ M.toMatroid.closure {a, b} ↔ x.1 ∈ line[K, a.1, b.1]) := fun a b x hab => by
    rw [mem_line_iff p]
    refine ⟨fun h1 => ?_, fun h1 => hclos _ _ (by rwa [image_pair])⟩
    by_contra h2
    have h3 : LinearIndepOn K v {x, a, b} :=
      (hpair b a hab.symm).insert (by rwa [image_pair])
    have h4 := OrientedMatroid.indep_toMatroid_ofVectors.2 h3
    refine h4.notMem_closure_sdiff_of_mem (mem_insert x _)
      (M.toMatroid.closure_subset_closure ?_ h1)
    have h5 : ∀ c : S, liftPoint K p c.1 ∈
        Submodule.span K {liftPoint K p a.1, liftPoint K p b.1} → c ≠ x := by
      rintro c h5 rfl
      exact h2 h5
    rintro c (rfl | rfl)
    · exact ⟨by simp, h5 _ (Submodule.subset_span (by simp))⟩
    · exact ⟨by simp, h5 _ (Submodule.subset_span (by simp))⟩
  have hbase : M.toMatroid.Indep {r', q', p'} := by
    refine OrientedMatroid.indep_toMatroid_ofVectors.2 (LinearIndepOn.insert (hpair p' q' fun h =>
      hpq (congrArg Subtype.val h)) fun h1 => hpqr ?_)
    rw [mem_line_iff p]
    rwa [image_pair, pair_comm] at h1
  have hM : M.rank = 3 := by
    have h1 : M.toMatroid.closure {r', q', p'} = univ := eq_univ_of_forall fun x => hclos _ x (by
      rw [image_insert_eq, image_pair, insert_comm, pair_comm, insert_comm]
      exact mem_span_triple hS hp hq hr x.2 hpq hpqr)
    have h2 := M.coe_rk univ
    rw [M.rk_univ, ← h1, Matroid.eRk_closure_eq, hbase.eRk_eq_encard,
      encard_insert_of_notMem (by
        rintro (h3 | h3)
        · exact hpqr ((show r = q from congrArg Subtype.val h3) ▸ right_mem_affineSpan_pair K p q)
        · exact hpqr ((show r = p from congrArg Subtype.val h3) ▸ left_mem_affineSpan_pair K p q)),
      encard_pair fun h3 => hpq (congrArg Subtype.val h3).symm] at h2
    exact_mod_cast h2
  have h0 : ∀ x, ¬M.toMatroid.IsLoop x := fun x hx => by
    have h1 := OrientedMatroid.isLoop_toMatroid_iff.1 hx (fun y => SignType.sign (1 : K))
      (OrientedMatroid.mem_covectors_ofVectors.2 ⟨LinearMap.snd K V K, fun y => rfl⟩)
    simp at h1
  have h1 : ∀ x, M.toMatroid.closure {x} = {x} := fun x => by
    refine Subset.antisymm (fun y hy => ?_) (M.toMatroid.subset_closure _ (by simp))
    by_contra hne
    have h1 := OrientedMatroid.indep_toMatroid_ofVectors.2 (hpair x y fun h => hne h.symm)
    refine h1.notMem_closure_sdiff_of_mem (mem_insert y _)
      (M.toMatroid.closure_subset_closure ?_ hy)
    rintro _ rfl
    exact ⟨by simp, fun h => hne h.symm⟩
  refine ⟨M, hM, h0, h1, ?_⟩
  -- the two-point lines are the traces of the ordinary lines
  let φ : AffineSubspace K P → Set S := fun L => Subtype.val ⁻¹' (L : Set P)
  have h2 : {L | M.IsLine L ∧ L.ncard = 2} = φ '' ordinaryLines K S := by
    ext L
    constructor
    · rintro ⟨hL, hL2⟩
      obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.1 hL2
      have h3 : (Subtype.val ⁻¹' (line[K, a.1, b.1] : Set P) : Set S) = {a, b} := by
        rw [← hL.1.closure]
        ext x
        exact (hline a b x hab).symm
      refine ⟨line[K, a.1, b.1], mem_ordinaryLines_iff.2 ⟨a, a.2, b, b.2, fun h => hab
        (Subtype.ext h), rfl, fun x hx hxL => ?_⟩, h3⟩
      have h4 : (⟨x, hx⟩ : S) ∈ ({a, b} : Set S) := h3 ▸ hxL
      exact h4.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨a, ha, b, hb, hab, rfl, h3⟩ := mem_ordinaryLines_iff.1 hL
      have hab' : (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
      have h4 : φ (line[K, a, b]) =
          M.toMatroid.closure {⟨a, ha⟩, ⟨b, hb⟩} := by
        ext x
        exact (hline _ _ x hab').symm
      refine ⟨h4 ▸ isLine_closure_pair h0 h1 hab', ncard_eq_two.2 ⟨_, _, hab', ?_⟩⟩
      refine Subset.antisymm (fun x hx => (h3 x x.2 hx).imp Subtype.ext Subtype.ext)
        (insert_subset (left_mem_affineSpan_pair K a b)
          (singleton_subset_iff.2 (right_mem_affineSpan_pair K a b)))
  rw [h2]
  refine InjOn.ncard_image fun L hL L' hL' h3 => ?_
  obtain ⟨a, ha, b, hb, hab, rfl, -⟩ := mem_ordinaryLines_iff.1 hL
  obtain ⟨a', ha', b', hb', -, rfl, h4⟩ := mem_ordinaryLines_iff.1 hL'
  have h5 : ∀ x : S, x.1 ∈ line[K, a, b] ↔ x.1 ∈ line[K, a', b'] := fun x =>
    Set.ext_iff.1 h3 x
  have h6 := h4 a ha ((h5 ⟨a, ha⟩).1 (left_mem_affineSpan_pair K a b))
  have h7 := h4 b hb ((h5 ⟨b, hb⟩).1 (right_mem_affineSpan_pair K a b))
  rcases h6 with rfl | rfl <;> rcases h7 with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · rw [pair_comm]
  · exact absurd rfl hab

end OrdinaryPoints

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The theorem of Kelly and Moser.** Let `S` be a set of `n` points in a plane over an ordered
field, not all on a line. Then at least `3 n / 7` lines contain exactly two points of `S`. -/
theorem kelly_moser {S : Set P} (hf : S.Finite) (hS : Coplanar K S) (h : ¬Collinear K S) :
    3 * S.ncard ≤ 7 * {L : AffineSubspace K P |
      Module.finrank K L.direction = 1 ∧ ((L : Set P) ∩ S).ncard = 2}.ncard := by
  have := hf.to_subtype
  obtain ⟨M, hM, h0, h1, h2⟩ := exists_orientedMatroid hS h
  exact h2 ▸ M.kelly_moser hM h0 h1

/-- **The theorem of Csima and Sawyer.** Let `S` be a set of `n ≠ 7` points in a plane over an
ordered field, not all on a line. Then at least `6 n / 13` lines contain exactly two points of
`S`. -/
theorem csima_sawyer {S : Set P} (hf : S.Finite) (hS : Coplanar K S) (h : ¬Collinear K S)
    (h7 : S.ncard ≠ 7) : 6 * S.ncard ≤ 13 * {L : AffineSubspace K P |
      Module.finrank K L.direction = 1 ∧ ((L : Set P) ∩ S).ncard = 2}.ncard := by
  have := hf.to_subtype
  obtain ⟨M, hM, h0, h1, h2⟩ := exists_orientedMatroid hS h
  exact h2 ▸ M.csima_sawyer hM h0 h1 h7

end TopComb
