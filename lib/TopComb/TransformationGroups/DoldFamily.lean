module

public import TopComb.TransformationGroups.DoldCylinder
public import TopComb.TransformationGroups.DoldDeformation

/-!
# Equivariant families of homotopy inverses

The mapping path contraction of an ordinary homotopy equivalence upgrades, after pulling back
to a numerable principal space, to a family of contractions equivariant for the diagonal action.
The resulting section supplies the inverse and its right homotopy. Evaluating the contraction at
the constant paths supplies the left homotopy.
-/

@[expose] public section

noncomputable section

open Set ContinuousMap TauCeti unitInterval

namespace TopComb.Dold

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace E] [MulAction G E]

/-- **Group coordinates on the rank partition.** For an invariant partition `π` with group
coordinates on its positive sets and a function `φ` positive only where some rank function of a
set of `n` indices is nonzero, the positive set of `φ` has a group coordinate. Indices of equal
rank occur on disjoint open pieces, so one coordinate can be chosen locally constantly. -/
theorem exists_rankCoordinate (π : PartitionOfUnity ι E)
    (hi : ∀ i (g : G) e, π i (g • e) = π i e)
    (hsec : ∀ i, ∃ s : C({e : E // 0 < π i e}, G),
      ∀ (g : G) e (h : 0 < π i (g • e.val)), s ⟨g • e.val, h⟩ = g * s e)
    (n : ℕ) (φ : C(E, ℝ))
    (hφ : ∀ x, 0 < φ x → ∃ S : Finset ι, S.card = n ∧ rankFun π S x ≠ 0) :
    ∃ s : C({e : E // 0 < φ e}, G),
      ∀ (g : G) e (h : 0 < φ (g • e.val)), s ⟨g • e.val, h⟩ = g * s e := by
  choose s hs using hsec
  let D := {e : E // 0 < φ e}
  have hex (e : D) := hφ e.val e.property
  choose S hS hp using hex
  have hne (e : D) : (S e).Nonempty :=
    ((rankFun_pos_iff π).mp ((rankFun_nonneg π _ _).lt_of_ne (hp e).symm)).1
  let i (e : D) := (hne e).choose
  have hpos (e : D) : 0 < π (i e) e.val :=
    pos_of_rankFun_ne_zero π (hp e) (hne e).choose_spec
  have heq (e x : D) (hx : rankFun π (S e) x.val ≠ 0) : i e = i x := by
    have hh : S e = S x := eq_of_card_eq_of_rankSet π ((hS e).trans (hS x).symm)
      ⟨x.val, support_rankFun_subset π _ hx, support_rankFun_subset π _ (hp x)⟩
    unfold i
    congr 1
    rw [hh]
  let k : D → G := fun e => s (i e) ⟨e.val, hpos e⟩
  have hk (e : D) (j : ι) (hj : i e = j) (hz : 0 < π j e.val) :
      k e = s j ⟨e.val, hz⟩ := by subst j; rfl
  refine ⟨⟨k, continuous_of_forall_isOpen fun e => ?_⟩, fun g z hz => ?_⟩
  · let W := {x : D | rankFun π (S e) x.val ≠ 0}
    have hc : Continuous fun x : D => rankFun π (S e) x.val :=
      (rankFun π (S e)).continuous.comp continuous_subtype_val
    refine ⟨W, isOpen_ne_fun hc continuous_const, hp e, ?_⟩
    have hw (x : W) : 0 < π (i e) x.val.val := by
      rw [heq e x.val x.2]
      exact hpos _
    exact ((s (i e)).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hw)).congr
      fun x => (hk _ _ (heq e x.val x.2).symm (hw x)).symm
  · let x : D := ⟨g • z.val, hz⟩
    have hy : rankFun π (S z) x.val ≠ 0 := by
      change rankFun π (S z) (g • z.val) ≠ 0
      rw [rankFun_apply_eq (fun j => hi j g z.val)]
      exact hp z
    have hz' : 0 < π (i z) (g • z.val) := by rw [hi]; exact hpos z
    exact (hk x _ (heq z x hy).symm hz').trans (hs (i z) g ⟨z.val, hpos z⟩ hz')

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- The inverse and both homotopies can be chosen continuously over a numerable
principal space and equivariantly for the diagonal actions. -/
theorem family [IsTopologicalGroup G] (π : PartitionOfUnity ι E)
    (hi : ∀ i (g : G) e, π i (g • e) = π i e)
    (hsec : ∀ i, ∃ s : C({e : E // 0 < π i e}, G),
      ∀ (g : G) e (h : 0 < π i (g • e.val)), s ⟨g • e.val, h⟩ = g * s e)
    (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ (L : C(E × Y, X)) (H : C(I × E × X, X)) (K : C(I × E × Y, Y)),
      (∀ (g : G) e y, L (g • e, g • y) = g • L (e, y)) ∧
      (∀ (g : G) t e x, H (t, g • e, g • x) = g • H (t, e, x)) ∧
      (∀ (g : G) t e y, K (t, g • e, g • y) = g • K (t, e, y)) ∧
      (∀ e x, H (0, e, x) = x) ∧ (∀ e x, H (1, e, x) = L (e, f x)) ∧
      (∀ e y, K (0, e, y) = y) ∧ (∀ e y, K (1, e, y) = f (L (e, y))) := by
  let P := MappingPathSpace f.toFun
  let act (g : G) (p : P) : P :=
    ⟨(g • p.val.1, ⟨fun u => g • p.val.2 u, continuous_const.smul p.val.2.continuous⟩),
      (congrArg (g • ·) p.property).trans (hf g p.val.1).symm⟩
  let : MulAction G P := {
    smul := act
    one_smul p := Subtype.ext (Prod.ext (one_smul G _)
      (ContinuousMap.ext fun u => one_smul G (p.val.2 u)))
    mul_smul g h p := Subtype.ext (Prod.ext (mul_smul g h _)
      (ContinuousMap.ext fun u => mul_smul g h (p.val.2 u))) }
  let : ContinuousSMul G P := ⟨by
    refine ((continuous_fst.smul continuous_snd.subtype_val.fst).prodMk ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.fst.smul (continuous_fst.snd.subtype_val.snd.eval continuous_snd)⟩
  obtain ⟨⟨s, hs⟩, C, h0, h1, hfix⟩ := mappingPathContraction f
  let q : P → Y := fun p => p.val.2 1
  obtain ⟨T, he, ht0, ht1, hq⟩ := contract (rankPartition π)
    (fun n (g : G) e => rankPartition_apply_eq (fun i => hi i g e) n)
    (fun n => exists_rankCoordinate π hi hsec n (rankPartition π n)
      (fun _ h => exists_rankFun_ne_zero_of_rankPartition_ne_zero π h.ne'))
    q (fun _ _ => rfl) C h0 h1 hfix
  -- The final contraction value depends only on the endpoint, so the choice of
  -- ordinary section does not affect the resulting equivariant family.
  let S : C(E × Y, P) := ⟨fun z => T (1, z.1, s z.2), by fun_prop⟩
  have hS (g : G) (e : E) (y : Y) : S (g • e, g • y) = g • S (e, y) := by
    change T (1, g • e, s (g • y)) = g • T (1, e, s y)
    rw [← he]
    exact ht1 _ _ _ ((hs _).trans (congrArg (g • ·) (hs y)).symm)
  let c := MappingPathSpace.incl f.toFun
  have hc (g : G) (x : X) : c (g • x) = g • c x := by
    apply Subtype.ext
    change (c (g • x)).val = (g • (c x).val.1, _)
    simp only [c, MappingPathSpace.incl_val]
    exact Prod.ext rfl (ContinuousMap.ext fun _ => hf g x)
  let H : C(I × E × X, X) := ⟨fun z => (T (z.1, z.2.1, c z.2.2)).val.1,
    (T.continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (c.continuous.comp continuous_snd.snd)))).subtype_val.fst⟩
  let K : C(I × E × Y, Y) := ⟨fun z => (S z.2).val.2 (σ z.1),
    (S.continuous.comp continuous_snd).subtype_val.snd.eval
      (continuous_symm.comp continuous_fst)⟩
  refine ⟨⟨fun z => (S z).val.1, S.continuous.subtype_val.fst⟩, H, K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun g e y => congrArg (fun p : P => p.val.1) (hS g e y)
  · intro g t e x
    change (T (t, g • e, c (g • x))).val.1 = _
    rw [hc, he]
    rfl
  · intro g t e y
    exact congrArg (fun p : P => p.val.2 (σ t)) (hS g e y)
  · intro e x
    change (T (0, e, c x)).val.1 = x
    rw [ht0]
    simp [c]
  · intro e x
    have h : q (c x) = q (s (f x)) := by
      change (c x).val.2 1 = (s (f x)).val.2 1
      rw [hs]
      simp [c]
    exact congrArg (fun p : P => p.val.1) (ht1 e _ _ h)
  · intro e y
    change (S (e, y)).val.2 (σ 0) = y
    rw [symm_zero]
    exact (hq 1 e (s y)).trans (hs y)
  · intro e y
    change (S (e, y)).val.2 (σ 1) = _
    rw [symm_one]
    exact (S (e, y)).property

end TopComb.Dold
