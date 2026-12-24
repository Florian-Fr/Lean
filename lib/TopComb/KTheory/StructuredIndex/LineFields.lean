module

public import TopComb.KTheory.EquivariantThom.LineBundles
public import TopComb.KTheory.StructuredIndex.IdempotentBundles

/-!
# The index of line bundles given by vector fields

Let `P` be a quantized space over `S`. A **line field** on `P` with values in a representation `V`
(`TopComb.EquivariantThom.LineField`) consists of equivariant continuous maps `ℂ → V → ℂ`,
depending on a point `s` of `P`, such that the composites are the identity and such that the
projection of `V` onto the line depends only on the image of `s` in `S`. The images of these
projections form a line bundle over `S`.

If the kernels `K_{m(n)}(s, t)` approach the products of `Kₙ(s, t)` with the pairings of the vectors
at `s` and `t`, then the representations on the functions of degree `m(n)` form an index sequence of
the line bundle (`TopComb.EquivariantThom.LineField.isIndex`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization

universe u v

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S] [Quantization P S]
  [CompactProbabilitySpace P] [MulAction G P] [MulAction G S] [Invariant G P]

theorem comp_square {C : Type*} [Category* C] {A B D : C} {a₁ : A ⟶ A} {a₂ : D ⟶ D}
    {e e' : A ⟶ B} {u u' : B ⟶ D} (h1 : a₁ ≫ e' = e) (h2 : u ≫ a₂ = u') :
    a₁ ≫ e' ≫ u' = (e ≫ u) ≫ a₂ := by
  subst h1 h2
  simp only [Category.assoc]

/-- A **line field**: an equivariant continuous family of lines in a representation `V`, given by
maps `ℂ → V → ℂ` with the composite one, whose projections depend only on the image in `S`. -/
structure LineField (P : Type) {S : Type} [TopologicalSpace P] [MeasureSpace P]
    [TopologicalSpace S] [Quantization P S] [MulAction G P] [MulAction G S] (V : FDRep ℂ G) where
  /-- The inclusion of the line. -/
  up : P → (FGModuleCat.of ℂ ℂ ⟶ V.V)
  /-- The projection onto the line. -/
  dn : P → (V.V ⟶ FGModuleCat.of ℂ ℂ)
  continuous_up : MatrixContinuous up
  continuous_dn : MatrixContinuous dn
  up_dn : ∀ s, up s ≫ dn s = 𝟙 _
  smul_up : ∀ (g : G) s, up s ≫ actionHom V g = up (g • s)
  smul_dn : ∀ (g : G) s, actionHom V g ≫ dn (g • s) = dn s
  /-- The projections, as a function on `S`. -/
  idem : S → (V.V ⟶ V.V)
  continuous_idem : MatrixContinuous idem
  smul_idem : ∀ (g : G) y, actionHom V g ≫ idem (g • y) = idem y ≫ actionHom V g
  idem_proj : ∀ s : P, idem (proj s) = dn s ≫ up s
  idem_idem : ∀ y, idem y ≫ idem y = idem y

namespace LineField

variable {V : FDRep ℂ G} (L : LineField P V)

/-- The line bundle over `S` given by a line field. -/
def bundle : ContinuousBundle G S :=
  idemBundle L.idem L.smul_idem L.continuous_idem L.idem_idem

variable (X) in
/-- The pullback of the line bundle to `X × S`. -/
def prodBundle : ContinuousBundle G (X × S) :=
  (pull (baseSnd G X S) continuous_baseSnd).obj L.bundle

omit [CompactProbabilitySpace P] [Invariant G P] in
theorem idemFun_prodBundle (x : X) (s : P) :
    idemFun (L.prodBundle X) (basePt x s) = L.dn s ≫ L.up s :=
  (idemFun_idemBundle L.idem L.smul_idem L.continuous_idem L.idem_idem (proj s)).trans
    (L.idem_proj s)

omit [CompactProbabilitySpace P] [Invariant G P] in
theorem dn_up_dn (s : P) : (L.dn s ≫ L.up s) ≫ L.dn s = L.dn s := by
  rw [Category.assoc, L.up_dn, Category.comp_id]

omit [CompactProbabilitySpace P] [Invariant G P] in
theorem up_dn_up (s : P) : L.up s ≫ L.dn s ≫ L.up s = L.up s := by
  rw [← Category.assoc, L.up_dn, Category.id_comp]

omit [Invariant G P] in
theorem integral_eq (m : ℕ) : fibreIntegral (fun s : P ↦
    (ofOp (evalAt P ℂ m s) ≫ L.up s) ≫ L.dn s ≫ ofOp (coeffAt P ℂ m s)) =
      𝟙 (FGModuleCat.of ℂ (Idx P m → ℂ)) := by
  have h (s : P) : (ofOp (evalAt P ℂ m s) ≫ L.up s) ≫ L.dn s ≫ ofOp (coeffAt P ℂ m s) =
      ofOp (coeffAt P ℂ m s ∘L evalAt P ℂ m s) := by
    rw [Category.assoc, ← Category.assoc (L.up s), L.up_dn, Category.id_comp, ofOp_comp]
  simp only [h]
  refine (fibreIntegral_linear (continuous_coeffAt_comp_evalAt (U := ℂ) m) ofOp).trans ?_
  rw [integral_coeffAt_comp_evalAt]
  rfl

variable (X) in
/-- The index presentation of the line bundle by the functions of degree `m`. -/
def datum (m : ℕ) : IndexDatum P (L.prodBundle X) ((trivial G X).obj (scalarRep G P m)) where
  incl _ s := ofOp (evalAt P ℂ m s) ≫ L.up s
  retr _ s := L.dn s ≫ ofOp (coeffAt P ℂ m s)
  continuous_incl := ((matrixContinuous_ofOp (continuous_evalAt m)).pull continuous_snd).comp
    (L.continuous_up.pull continuous_snd)
  continuous_retr := (L.continuous_dn.pull continuous_snd).comp
    ((matrixContinuous_ofOp (continuous_coeffAt m)).pull continuous_snd)
  smul_incl g _ s := by
    have h : actionHom (scalarRep G P m) g ≫ ofOp (evalAt P ℂ m (g • s)) ≫ L.up (g • s) =
        (ofOp (evalAt P ℂ m s) ≫ L.up s) ≫ actionHom V g :=
      comp_square (actionHom_scalarRep_evalAt m g s) (L.smul_up g s)
    exact h
  smul_retr g _ s := by
    have h : actionHom V g ≫ L.dn (g • s) ≫ ofOp (coeffAt P ℂ m (g • s)) =
        (L.dn s ≫ ofOp (coeffAt P ℂ m s)) ≫ actionHom (scalarRep G P m) g :=
      comp_square (L.smul_dn g s) (coeffAt_actionHom_scalarRep m g s).symm
    exact h
  idem_incl _ _ := (congrArg (· ≫ _) (idemFun_trivial _ _)).trans (Category.id_comp _)
  incl_idem x s := by
    refine (congrArg (_ ≫ ·) (L.idemFun_prodBundle x s)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (L.up_dn_up s))
  idem_retr x s := by
    refine (congrArg (· ≫ _) (L.idemFun_prodBundle x s)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (L.dn_up_dn s))
  retr_idem _ _ := (congrArg (_ ≫ ·) (idemFun_trivial _ _)).trans (Category.comp_id _)
  integral_eq x := (L.integral_eq m).trans (idemFun_trivial (scalarRep G P m) x).symm

omit [CompactProbabilitySpace P] [Invariant G P] in
theorem comp_eq_smul (s t : P) (c : ℂ) (h : L.up t ≫ L.dn s = c • 𝟙 _) :
    (L.dn t ≫ L.up t) ≫ L.dn s ≫ L.up s = c • (L.dn t ≫ L.up s) := by
  rw [Category.assoc, ← Category.assoc (L.up t), h, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]

/-- **The index of the line bundle of a line field.** Let `c(s, t)` be the scalar given by the
composite of the inclusion of the line at `t` and the projection onto the line at `s`. If the
differences of `K_{m(n)}(s, t)` and `Kₙ(s, t) c(s, t)` converge to zero, then the representations on
the functions of degree `m(n)` form an index sequence. -/
theorem isIndex [CompactSpace X] (m : ℕ → ℕ) (c : P → P → ℂ)
    (hc : ∀ s t, L.up t ≫ L.dn s = c s t • 𝟙 _)
    (h : KernelNull fun (n : ℕ) (_ : X) (s t : P) ↦ kernel (m n) s t - kernel n s t * c s t) :
    IsIndex P (L.prodBundle X) fun n ↦ (trivial G X).obj (scalarRep G P (m n)) := by
  refine ⟨fun n ↦ L.datum X (m n), ?_⟩
  let E := L.prodBundle X
  let B (_ : X) (s t : P) : E.ambient.V ⟶ E.ambient.V := L.dn t ≫ L.up s
  have hB : MatrixContinuous fun p : X × P × P ↦ B p.1 p.2.1 p.2.2 :=
    (L.continuous_dn.pull (continuous_snd.comp continuous_snd)).comp
      (L.continuous_up.pull (continuous_fst.comp continuous_snd))
  have h1 := h.family (fun x s t ↦ LinearMap.toSpanSingleton ℂ _ (B x s t)) fun c ↦
    hB.linear (c • LinearMap.id)
  refine h1.congr fun n x s t ↦ ?_
  have h3 : (L.datum X (m n)).kernelFun x s t = kernel (m n) s t • B x s t := by
    change (L.dn t ≫ ofOp (coeffAt P ℂ (m n) t)) ≫ ofOp (evalAt P ℂ (m n) s) ≫ L.up s = _
    rw [Category.assoc, ← Category.assoc (ofOp _), ofOp_comp, evalAt_comp_coeffAt, map_smul,
      Linear.smul_comp, Linear.comp_smul]
    rfl
  have h4 : IndexMaps.modelFun E x s t = c s t • B x s t := by
    rw [IndexMaps.modelFun, L.idemFun_prodBundle, L.idemFun_prodBundle]
    exact L.comp_eq_smul s t _ (hc s t)
  rw [indexDefect, h3, h4, LinearMap.toSpanSingleton_apply, smul_smul, ← sub_smul]

end LineField

end TopComb.EquivariantThom
