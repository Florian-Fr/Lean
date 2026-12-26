module

public import TopComb.Arrangement.Deligne.SalvettiFunctor
public import TopComb.Nerve.UpperFiber
public import TopComb.Nerve.FiniteSubcomplexes

/-!
# The covering given by the groupoid of galleries is contractible

Let `l` be a simplicial arrangement of hyperplanes in a real vector space of finite dimension and
let `R₀` be a region. The main theorem of this file is that the poset of the triples `(A, C, g)` of
a region `C`, a face `A` of `C` and a morphism `g` from `R₀` to `C` in the groupoid of galleries has
a contractible order complex. It is the poset of the covering of the Salvetti complex that belongs
to the groupoid of galleries.

The proof first treats the triples `(A, C, h)` for which `h` is a class of positive galleries. For
such a triple let `top (A, C, h)` be the class `h`, continued by the minimal galleries from `C` to
the region that is opposite to `C` at `A`. For a finite set `T` of classes that is closed under
taking initial pieces, the triples with `top (A, C, h) ∈ T` have a contractible order complex. This
is proved by induction on the number of the elements of `T`: a class `h` of maximal weight can be
removed from `T`. The vertex `(D, D, h)` can be removed, since the triples below it have a least
element, by the theorem on the greatest minimal end of `h`; and then all the other triples with the
top `h` can be removed, since the triples above such a triple `(A, C, h')` that remain correspond to
the faces `B ≥ A` with `¬ B ≤ D`, whose union is a star-shaped set.

A finite set of triples `(A, C, g)` with `g` in the groupoid has a common denominator. So it lies in
a copy of one of these finite contractible posets.

## Main results

* `AffineArrangement.IsSimplicial.contractibleSpace_posArrow`: the statement for the finite sets of
  classes of positive galleries;
* `AffineArrangement.IsSimplicial.contractibleSpace_arrowPoset`: the statement for the groupoid.

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* L. Paris, *Universal cover of Salvetti's complex and topology of simplicial arrangements of
  hyperplanes*, Trans. Amer. Math. Soc. 340 (1993), 149–178.
-/

@[expose] public section

open Set CategoryTheory TauCeti.AbstractSimplicialComplex
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

open Gallery SalvettiPoset PosArrow

section Order

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {l : ι → V →ₗ[K] K} [Finite ι] {R₀ : Region l}

/-- A set of classes of galleries with the starting point `R₀` is closed if it contains with a class
`f.step D` also the class `f`. -/
def IsClosedGerm (T : Set (Germ R₀)) : Prop :=
  ∀ (f : Germ R₀) (D : Region l), f.step D ∈ T → f ∈ T

/-- The vertex `(D, D, h)`. -/
def vertexArrow (h : Germ R₀) : PosArrow R₀ := of (ofLE h.1.face h.1 le_rfl) h.2

theorem far_ofLE_self (D : Region l) : (ofLE D.face D le_rfl).far = D :=
  Region.ext fun i => by
    rw [signs_far, ite_eq_right]
    · rfl
    · exact D.ne_zero i

theorem top_vertexArrow (h : Germ R₀) : top (vertexArrow h) = h := by
  exact h.step_eq_self (far_ofLE_self h.1)

/-- A triple whose region is its own opposite region is a vertex. -/
theorem eq_vertexArrow {a : PosArrow R₀} (h : a.base.far = a.base.reg) :
    a = vertexArrow ⟨a.base.reg, a.gal⟩ := by
  obtain ⟨p, g⟩ := a
  obtain ⟨A, C, hC, hA⟩ := p
  obtain rfl : A = C := by
    refine Face.ext (funext fun i => ?_)
    have h1 : (if A.signs i = 0 then -C.signs i else A.signs i) = C.signs i :=
      congrArg (fun D : Region l => D.signs i) h
    split_ifs at h1 with h2
    · have h3 : ∀ a : SignType, a ≠ 0 → -a ≠ a := by decide
      exact absurd h1 (h3 _ (hC i))
    · exact h1
  rfl

omit [IsStrictOrderedRing K] in
/-- The vertices are maximal elements. -/
theorem eq_of_vertexArrow_le {h : Germ R₀} {a : PosArrow R₀} (ha : vertexArrow h ≤ a) :
    a = vertexArrow h := by
  refine (ArrowPoset.eq_of_le_of_le ha le_rfl (le_antisymm ?_ ha.1))
  have h1 : a.base.face = h.1.face := by
    refine Face.ext (funext fun i => (ha.1.1 i (h.1.ne_zero i)).symm)
  have h2 : a.base.reg = h.1 := Region.ext fun i => by
    rw [signs_reg_of_le ha.1 i, h1]
    exact ite_eq_right (h.1.ne_zero i)
  exact (ext_reg h1 h2).le

theorem mem_of_top_mem {T : Set (Germ R₀)} (hT : IsClosedGerm T) {a : PosArrow R₀}
    (h : top a ∈ T) : (⟨a.base.reg, a.gal⟩ : Germ R₀) ∈ T :=
  hT ⟨a.base.reg, a.gal⟩ a.base.far h

theorem top_mem_of_le {T : Set (Germ R₀)} (hT : IsClosedGerm T) {a b : PosArrow R₀} (hab : a ≤ b)
    (h : top a ∈ T) : top b ∈ T := by
  rw [top_eq hab] at h
  exact hT _ _ h

theorem finite_top_mem {T : Set (Germ R₀)} (hT : IsClosedGerm T) (hfin : T.Finite) :
    Finite {a : PosArrow R₀ // top a ∈ T} := by
  have := hfin.to_subtype
  refine Finite.of_injective
    (fun a => (a.1.base, (⟨_, mem_of_top_mem hT a.2⟩ : T))) fun a b h => Subtype.ext ?_
  obtain ⟨⟨p, g⟩, ha⟩ := a
  obtain ⟨⟨q, g'⟩, hb⟩ := b
  obtain rfl : p = q := congrArg Prod.fst h
  have h1 : (⟨p.reg, g⟩ : Germ R₀) = ⟨p.reg, g'⟩ := congrArg Subtype.val (congrArg Prod.snd h)
  exact congrArg (of p) (eq_of_heq (Sigma.mk.inj h1).2)

omit [IsStrictOrderedRing K] in
theorem eq_id_of_isClosedGerm_of_weight {T : Set (Germ R₀)} {h : Germ R₀}
    (hmax : ∀ f ∈ T, weight f.2 ≤ weight h.2) (h0 : weight h.2 = 0) :
    T ⊆ {⟨R₀, 𝟙 _⟩} := fun f hf =>
  eq_of_weight_eq_zero (Nat.le_zero.1 (h0 ▸ hmax f hf))

omit [IsStrictOrderedRing K] in
/-- A class of maximal weight can be removed from a closed set. -/
theorem IsClosedGerm.sdiff {T : Set (Germ R₀)} (hT : IsClosedGerm T) {h : Germ R₀}
    (hmax : ∀ f ∈ T, weight f.2 ≤ weight h.2) : IsClosedGerm (T \ {h}) := by
  rintro f D ⟨h1, h2⟩
  refine ⟨hT _ _ h1, ?_⟩
  rintro rfl
  have h3 := hmax _ h1
  rw [Germ.weight_step] at h3
  exact h2 (f.step_eq_self (eq_of_d_eq_zero (by omega)).symm)

end Order

section Real

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {l : ι → V →ₗ[ℝ] ℝ} [Finite ι] {R₀ : Region l}

omit [FiniteDimensional ℝ V] in
/-- The triples below the vertex `(D, D, h)` for a class `h` of maximal weight in `T` have a least
element. -/
theorem IsSimplicial.contractibleSpace_below_vertexArrow (hl : IsSimplicial l) {T : Set (Germ R₀)}
    {h : Germ R₀} (hh : h ∈ T) (hmax : ∀ f ∈ T, weight f.2 ≤ weight h.2) (h0 : weight h.2 ≠ 0) :
    ContractibleSpace (orderComplex
      {a : PosArrow R₀ // (top a ∈ T ∧ a ≠ vertexArrow h) ∧ a ≤ vertexArrow h}).Realization := by
  have := hl.hasLocalJoins
  obtain ⟨D, h⟩ := h
  obtain ⟨G, hG⟩ := exists_greatest_endsWith h
  have hGD : G ≠ D := by
    rintro rfl
    rcases hom_cases h with h1 | ⟨E, hE, g, hg⟩
    · exact h0 (congrArg (fun f : Germ R₀ => weight f.2) h1)
    · exact hE.1 ((hG E).1 ⟨g, hg⟩).eq_of_self
  obtain ⟨A₀, ⟨⟨hA₀, hB₀⟩, hleast⟩, hne⟩ := hl.exists_isLeast_face D G
  replace hne := hne hGD
  obtain ⟨u, hu⟩ := (hG _).2 hB₀
  -- the least element
  let x₀ : PosArrow R₀ := of (ofLE A₀ (Region.oppAt A₀ D) (Region.le_ofFace _ _)) u
  have hx₀ : x₀ ≤ vertexArrow ⟨D, h⟩ := by
    refine le_iff_gal.2 ⟨⟨hA₀, funext fun i => ?_⟩, hu.symm⟩
    exact (ite_eq_right (D.ne_zero i)).symm
  have hne₀ : x₀ ≠ vertexArrow ⟨D, h⟩ := fun h' => hne (congrArg (fun a => a.base.face) h')
  have hfar : x₀.base.far = D := Region.ext fun i => by
    have h1 : A₀.signs i = 0 ∨ A₀.signs i = D.signs i := or_iff_not_imp_left.2 fun h => hA₀ i h
    change (if A₀.signs i = 0 then -(if A₀.signs i = 0 then -D.signs i else A₀.signs i)
      else A₀.signs i) = D.signs i
    rcases h1 with h1 | h1
    · simp [h1]
    · simp [h1, D.ne_zero i]
  have htop : top x₀ = ⟨D, h⟩ := by
    rw [top_eq hx₀, top_vertexArrow]
    exact Germ.step_eq_self _ hfar
  let _ : OrderBot {a : PosArrow R₀ // (top a ∈ T ∧ a ≠ vertexArrow ⟨D, h⟩) ∧
      a ≤ vertexArrow ⟨D, h⟩} :=
    { bot := ⟨x₀, ⟨htop ▸ hh, hne₀⟩, hx₀⟩
      bot_le := by
        rintro ⟨a, ⟨ha, hav⟩, hle⟩
        change x₀ ≤ a
        have h1 : a.base.face ≤ D.face := hle.1.1
        have h2 : a.gal ≫ geod a.base.reg D = h := (le_iff_gal.1 hle).2
        have h3 : a.base.far = D := by
          have h4 := hmax _ ha
          rw [top_eq hle, Germ.weight_step, top_vertexArrow] at h4
          change weight h + d D a.base.far ≤ weight h at h4
          exact (eq_of_d_eq_zero (by omega)).symm
        have h4 : a.base.reg = Region.oppAt a.base.face D := Region.ext fun i => by
          have h5 := (signs_far a.base i).symm.trans (congrArg (fun E : Region l => E.signs i) h3)
          have h6 := a.base.face_eq i
          have h7 : D.signs i ≠ 0 := D.ne_zero i
          rw [Region.signs_oppAt]
          revert h5 h6 h7
          generalize a.base.reg.signs i = x
          generalize a.base.face.signs i = y
          generalize D.signs i = z
          revert x y z
          decide
        have h5 : A₀ ≤ a.base.face := hleast ⟨h1, (hG _).1 (h4 ▸ ⟨a.gal, h2.symm⟩)⟩
        have h6 : x₀.base ≤ a.base := by
          refine ⟨h5, funext fun i => ?_⟩
          have h6 : a.base.region.signs i = _ :=
            (congrArg (fun E : Region l => E.signs i) h4).trans (Region.signs_oppAt _ _ _)
          have h7 : A₀.signs i = 0 ∨ A₀.signs i = a.base.face.signs i :=
            or_iff_not_imp_left.2 fun h => h5 i h
          rw [h6]
          change _ = if a.base.face.signs i = 0 then (if A₀.signs i = 0 then -D.signs i else
            A₀.signs i) else a.base.face.signs i
          split_ifs with h8 h9
          · rfl
          · exact absurd (h7.resolve_left h9 ▸ h8) h9
          · rfl
        refine le_iff_gal.2 ⟨h6, cancel_geod (Y := D) ?_⟩
        rw [Category.assoc, h2, hu]
        exact congrArg (u ≫ ·) (geod_comp_geod (btw_reg h6 hle.1)) }
  exact
          PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot

/-- The triples above a triple with the top `h` that are not removed. -/
theorem contractibleSpace_above {T : Set (Germ R₀)} (hT : IsClosedGerm T) {h : Germ R₀}
    {a : PosArrow R₀} (ha : top a = h) (haT : top a ∈ T) (hav : a ≠ vertexArrow h) :
    ContractibleSpace (orderComplex
      {b : PosArrow R₀ // top b ∈ T \ {h} ∧ a ≤ b}).Realization := by
  classical
  let D := h.1
  have hD : a.base.far = D := congrArg Sigma.fst ha
  have hDi : ∀ i, D.signs i = if a.base.face.signs i = 0 then -a.base.reg.signs i else
      a.base.face.signs i := fun i => by rw [← hD, signs_far]
  let S : Set (Face (centralForms l)) := {B | a.base.face ≤ B ∧ ¬ B ≤ D.face}
  -- the triples correspond to the faces in `S`
  have key : ∀ b, a ≤ b → (top b ∈ T \ {h} ↔ ¬ b.base.face ≤ D.face) := by
    intro b hb
    refine ⟨fun h1 h2 => h1.2 ?_, fun h1 => ⟨top_mem_of_le hT hb haT, fun h2 => h1 ?_⟩⟩
    · have h3 : b.base.far = a.base.far := by
        rw [hD]
        refine Region.ext fun i => ?_
        have h4 : b.base.face.signs i = 0 ∨ b.base.face.signs i = D.signs i :=
          or_iff_not_imp_left.2 fun h => h2 i h
        rw [signs_far, signs_reg_of_le hb.1]
        rcases eq_or_ne (b.base.face.signs i) 0 with h5 | h5
        · have h6 : a.base.face.signs i = 0 :=
            (face_eq_of_le hb.1 i).elim id fun h => h.trans h5
          rw [hDi, h5, h6]
          simp
        · rw [ite_eq_right h5, h4.resolve_left h5]
      rw [mem_singleton_iff, ← ha, top_eq hb]
      exact ((top b).step_eq_self h3.symm).symm
    · have h3 : b.base.far = D := congrArg Sigma.fst (mem_singleton_iff.1 h2)
      rw [← h3]
      exact Region.le_ofFace _ _
  let ε : Set.Ici a ≃o Set.Ici a.base.face :=
    (ArrowPoset.iciOrderIso a).trans (SalvettiPoset.iciOrderIso a.base)
  let e : {b : PosArrow R₀ // top b ∈ T \ {h} ∧ a ≤ b} ≃o S :=
    { toFun := fun b => ⟨(ε ⟨b.1, b.2.2⟩).1, (ε ⟨b.1, b.2.2⟩).2, (key _ b.2.2).1 b.2.1⟩
      invFun := fun B => ⟨(ε.symm ⟨B.1, B.2.1⟩).1, (key _ (ε.symm ⟨B.1, B.2.1⟩).2).2 B.2.2,
        (ε.symm ⟨B.1, B.2.1⟩).2⟩
      left_inv := fun b => Subtype.ext (by
        change (ε.symm (ε ⟨b.1, b.2.2⟩)).1 = b.1
        rw [ε.symm_apply_apply])
      right_inv := fun B => Subtype.ext (by
        change (ε (ε.symm ⟨B.1, B.2.1⟩)).1 = B.1
        rw [ε.apply_symm_apply])
      map_rel_iff' := fun {b c} => ε.le_iff_le (x := ⟨b.1, b.2.2⟩) (y := ⟨c.1, c.2.2⟩) }
  -- the union of the faces in `S` is star-shaped
  have hS : IsUpperSet S := fun B B' h1 h2 => ⟨h2.1.trans h1, fun h3 => h2.2 (h1.trans h3)⟩
  obtain ⟨z, hz⟩ := exists_faceOf_eq a.base.reg.face
  have hzi : ∀ i, SignType.sign (l i z) = a.base.reg.signs i := fun i =>
    congrArg (fun B : Face (centralForms l) => B.signs i) hz
  have hstar : StarConvex ℝ z {x | faceOf (centralForms l) x ∈ S} := by
    rintro y ⟨hy, hy'⟩ s t hs ht hst
    refine ⟨convex_openStar a.base.face (by
      change _ ≤ faceOf _ z
      rw [hz]
      exact a.base.face_le_region) hy hs ht hst, fun h1 => hy' fun i hi => ?_⟩
    by_contra h2
    have hyi : SignType.sign (l i y) = a.base.reg.signs i := by
      have h3 : a.base.face.signs i = 0 := by
        by_contra h3
        refine h2 ?_
        change _ = D.signs i
        rw [hDi, ite_eq_right h3]
        exact (hy i h3).symm
      have h4 : SignType.sign (l i y) ≠ -a.base.reg.signs i := by
        change ¬ _ = D.signs i at h2
        rwa [hDi, ite_eq_left h3] at h2
      have h5 : SignType.sign (l i y) ≠ 0 := hi
      have h6 := a.base.reg_ne_zero i
      revert h4 h5 h6
      generalize SignType.sign (l i y) = u
      generalize a.base.reg.signs i = v
      revert u v
      decide
    have h3 : SignType.sign (l i (s • z + t • y)) = a.base.reg.signs i := by
      rw [← hzi, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [← sign_add_mul_sub ((hzi i).trans hyi.symm) ht (by linarith : t ≤ 1)]
      congr 1
      rw [show s = 1 - t by linarith]
      ring
    refine h2 (hyi.trans (h3.symm.trans (h1 i ?_)))
    change SignType.sign (l i (s • z + t • y)) ≠ 0
    rw [h3]
    exact a.base.reg_ne_zero i
  have hne : ({x | faceOf (centralForms l) x ∈ S}).Nonempty := by
    refine ⟨z, ?_⟩
    change faceOf _ z ∈ S
    rw [hz]
    refine ⟨a.base.face_le_region, fun h1 => hav ?_⟩
    have h2 : a.base.reg = D := Region.ext fun i => h1 i (a.base.reg_ne_zero i)
    rw [eq_vertexArrow (hD.trans h2.symm), ← ha]
    refine congrArg vertexArrow ((Germ.step_eq_self _ ?_).symm)
    exact hD.trans h2.symm
  have := contractibleSpace_orderComplex_of_isUpperSet hS (hstar.contractibleSpace hne)
  exact (Nerve.orderComplexHomeomorphOfOrderIso e).contractibleSpace

/-- **The triples `(A, C, h)` with classes `h` of positive galleries.** Let `T` be a finite set of
classes of positive galleries from `R₀` that is closed under taking initial pieces. Then the order
complex of the poset of the triples `a` with `top a ∈ T` is contractible. -/
theorem IsSimplicial.contractibleSpace_posArrow (hl : IsSimplicial l) {T : Set (Germ R₀)}
    (hfin : T.Finite) (hT : IsClosedGerm T) (h1 : ⟨R₀, 𝟙 _⟩ ∈ T) :
    ContractibleSpace (orderComplex {a : PosArrow R₀ // top a ∈ T}).Realization := by
  classical
  induction hn : T.ncard using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    obtain ⟨h, hh, hmax⟩ := hfin.exists_maximalFor (fun f => weight f.2) T ⟨_, h1⟩
    replace hmax : ∀ f ∈ T, weight f.2 ≤ weight h.2 := fun f hf =>
      (le_total (weight f.2) (weight h.2)).elim id fun h' => hmax hf h'
    by_cases h0 : weight h.2 = 0
    · obtain rfl : T = {⟨R₀, 𝟙 _⟩} :=
        Subset.antisymm (eq_id_of_isClosedGerm_of_weight hmax h0) (singleton_subset_iff.2 h1)
      refine Nerve.contractibleSpace_realization_orderComplex_of_forall_le
        ⟨vertexArrow ⟨R₀, 𝟙 _⟩, top_vertexArrow _⟩ fun a => le_of_eq (Subtype.ext ?_)
      obtain ⟨a, ha⟩ := a
      have h2 : (⟨a.base.reg, a.gal⟩ : Germ R₀) = ⟨R₀, 𝟙 _⟩ := mem_of_top_mem hT ha
      have h3 : a.base.far = R₀ := congrArg Sigma.fst (mem_singleton_iff.1 ha)
      exact (eq_vertexArrow (h3.trans (congrArg Sigma.fst h2).symm)).trans (congrArg vertexArrow h2)
    · have hh0 : h ≠ ⟨R₀, 𝟙 _⟩ := by
        rintro rfl
        exact h0 rfl
      have hT' := hT.sdiff hmax
      have ih' := ih (T \ {h}).ncard (hn ▸ ncard_sdiff_singleton_lt_of_mem hh hfin)
        (hfin.subset sdiff_subset) hT' ⟨h1, hh0.symm⟩ rfl
      have := finite_top_mem hT hfin
      let i₁ : {a : PosArrow R₀ // top a ∈ T ∧ a ≠ vertexArrow h} →o
          {a : PosArrow R₀ // top a ∈ T} :=
        ⟨fun a => ⟨a.1, a.2.1⟩, fun _ _ h => h⟩
      have : Finite {a : PosArrow R₀ // top a ∈ T ∧ a ≠ vertexArrow h} :=
        Finite.of_injective i₁ fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
      let i₂ : {a : PosArrow R₀ // top a ∈ T \ {h}} →o
          {a : PosArrow R₀ // top a ∈ T ∧ a ≠ vertexArrow h} :=
        ⟨fun a => ⟨a.1, a.2.1, by rintro h'; exact a.2.2 (h' ▸ top_vertexArrow h)⟩, fun _ _ h => h⟩
      obtain ⟨e₁, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap i₁ fun y => by
        by_cases hy : y.1 = vertexArrow h
        · have := hl.contractibleSpace_below_vertexArrow hh hmax h0
          let e : {a : PosArrow R₀ // (top a ∈ T ∧ a ≠ vertexArrow h) ∧ a ≤ vertexArrow h} ≃o
              {x // i₁ x ≤ y} :=
            { toFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2.trans hy.ge⟩
              invFun := fun a => ⟨a.1.1, a.1.2, (show a.1.1 ≤ y.1 from a.2).trans hy.le⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          exact (Nerve.orderComplexHomeomorphOfOrderIso e).symm.contractibleSpace
        · exact Nerve.contractibleSpace_realization_orderComplex_of_forall_le
            ⟨⟨y.1, y.2, hy⟩, le_rfl⟩ fun a => a.2
      obtain ⟨e₂, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_ge i₂ fun y => by
        by_cases hy : top y.1 = h
        · have := contractibleSpace_above hT hy y.2.1 y.2.2
          let e : {b : PosArrow R₀ // top b ∈ T \ {h} ∧ y.1 ≤ b} ≃o {x // y ≤ i₂ x} :=
            { toFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
              invFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          exact (Nerve.orderComplexHomeomorphOfOrderIso e).symm.contractibleSpace
        · let _ : OrderBot {x // y ≤ i₂ x} :=
            { bot := ⟨⟨y.1, y.2.1, hy⟩, le_rfl⟩
              bot_le := fun a => a.2 }
          exact
          PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot
      exact (e₂.trans e₁).symm.contractibleSpace

/-- **The covering of the Salvetti poset given by the groupoid of galleries is contractible.** For a
simplicial arrangement, the poset of the triples `(A, C, g)` of a region `C`, a face `A` of `C` and
a morphism `g` from `R₀` to `C` in the groupoid of galleries has a contractible order complex. -/
theorem IsSimplicial.contractibleSpace_arrowPoset (hl : IsSimplicial l) (R₀ : Region l) :
    ContractibleSpace
      (orderComplex (ArrowPoset (salvettiGalFunctor l) (gpt R₀))).Realization := by
  classical
  have := hl.hasLocalJoins
  let E := ArrowPoset (salvettiGalFunctor l) (gpt R₀)
  let g : ∀ e : E, gpt R₀ ⟶ gpt e.base.reg := fun e => e.hom
  suffices h : ContractibleSpace (Nerve.Poly (orderComplex E).toPreAbstractSimplicialComplex) from
    (Nerve.realizationHomeomorph _).contractibleSpace
  refine Nerve.contractibleSpace_poly_of_finite_faces ⟨{⟨ofLE R₀.face R₀ le_rfl, 𝟙 _⟩}, ?_⟩
    fun W hW hWK => ?_
  · exact mem_orderComplex_iff.2 ⟨Finset.singleton_nonempty _, by simp⟩
  let s : Finset E := hW.toFinset.biUnion id
  obtain ⟨C₀, t, ht⟩ := exists_common_denominator s (fun e => e.base.reg) g
  have ht' : ∀ e ∈ s, ∃ n, ∃ h : pt C₀ ⟶ pt e.base.reg, gmk t ≫ g e = gmk h ∧
      weight (top (of e.base h)).2 ≤ n := fun e he =>
    let ⟨h, hh⟩ := ht e he
    ⟨_, h, hh, le_rfl⟩
  choose! n hn using ht'
  let T : Set (Germ C₀) := {f | weight f.2 ≤ s.sup n}
  have hTfin : T.Finite := finite_weight_le C₀ _
  have hT : IsClosedGerm T := fun f D hf => by
    change weight (f.step D).2 ≤ _ at hf
    rw [Germ.weight_step] at hf
    exact (Nat.le_add_right _ _).trans hf
  have := hl.contractibleSpace_posArrow hTfin hT (Nat.zero_le _)
  let j : {a : PosArrow C₀ // top a ∈ T} ↪o E :=
    OrderEmbedding.ofMapLEIff (fun a => ⟨a.1.base, inv (gmk t) ≫ gmk a.1.gal⟩) fun a b => by
      have h1 : (inv (gmk t) ≫ gmk a.1.gal) ≫ gmk (geod a.1.base.reg b.1.base.reg) =
          inv (gmk t) ≫ gmk b.1.gal ↔ a.1.gal ≫ geod a.1.base.reg b.1.base.reg = b.1.gal := by
        rw [Category.assoc, cancel_epi, ← gmk_comp]
        exact ⟨fun h => gmk_injective h, fun h => congrArg gmk h⟩
      exact ⟨fun h => le_iff_gal.2 ⟨h.1, h1.1 h.2⟩, fun h =>
        ⟨(le_iff_gal.1 h).1, h1.2 (le_iff_gal.1 h).2⟩⟩
  refine ⟨Nerve.fullSub (orderComplex E).toPreAbstractSimplicialComplex (range j), ?_,
    fun σ hσ => ⟨hWK σ hσ, fun e he => ?_⟩, (Nerve.orderComplexHomeomorph j).symm.contractibleSpace⟩
  · exact fun σ hσ => hσ.1
  · have hes : e ∈ s := Finset.mem_biUnion.2 ⟨σ, hW.mem_toFinset.2 hσ, he⟩
    obtain ⟨h, h1, h2⟩ := hn e hes
    refine ⟨⟨of e.base h, h2.trans (Finset.le_sup hes)⟩, congrArg (ArrowPoset.mk e.base) ?_⟩
    change inv (gmk t) ≫ gmk h = g e
    rw [← h1, IsIso.inv_hom_id_assoc]

end Real

end TopComb.AffineArrangement
