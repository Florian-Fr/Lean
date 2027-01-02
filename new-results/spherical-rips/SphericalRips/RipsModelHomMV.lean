import SphericalRips.RipsModelHomCyl

/-!
# The Mayer–Vietoris sequence of a double mapping cylinder

For `W = M ∪^h_A Q`, the double mapping cylinder of `f : A → M` and `g : A → Q`, the
Mayer–Vietoris sequence of the open cover `U ∪ V` (module `RipsModelHomCyl`), read through the
homotopy equivalences `U ≃ M`, `V ≃ Q` and `U ∩ V ≃ A`, is the long exact sequence

`⋯ → H_k(A) --(f_*, -g_*)--> H_k(M) ⊕ H_k(Q) --(i_M + i_Q)--> H_k(W) --δ--> H_{k-1}(A) → ⋯`

(`exact₁`, `exact₂`, `exact₃`). This is the sequence used in the proof of `prop:Wpmodels` of the
manuscript.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Topology Set

namespace SphericalRips.ModelHom

variable {A M Q : Type} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace Q]

theorem hs_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(X, Y)) (b : C(Y, Z)) (k : ℕ) :
    hs (TopCat.ofHom a) k ≫ hs (TopCat.ofHom b) k = hs (TopCat.ofHom (b.comp a)) k :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Rz).map_comp _ _).symm

theorem hs_eq_of_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : C(X, Y)} (h : a.Homotopic b) (k : ℕ) :
    hs (TopCat.ofHom a) k = hs (TopCat.ofHom b) k :=
  ModuleCat.hom_ext (ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ k h)

/-- A homotopy equivalence induces an isomorphism on integral homology. -/
def hsIsoOfHEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) : HS (TopCat.of X) k ≅ HS (TopCat.of Y) k :=
  e.singularHomologyIso Rz k

theorem hsIsoOfHEq_hom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    (hsIsoOfHEq e k).hom = hs (TopCat.ofHom e.toFun) k := rfl

namespace DMC

variable (f : C(A, M)) (g : C(A, Q))

/-- The map `M → W`. -/
def ofMMap : C(M, DMC f g) := ⟨ofM, (continuous_π f g).comp continuous_inl⟩
/-- The map `Q → W`. -/
def ofQMap : C(Q, DMC f g) := ⟨ofQ, (continuous_π f g).comp (continuous_inr.comp continuous_inr)⟩

/-- The first map of the Mayer–Vietoris sequence, `(f_*, -g_*)`. -/
def α (k : ℕ) : HS (TopCat.of A) k ⟶ HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k :=
  biprod.lift (hs (TopCat.ofHom f) k) (-hs (TopCat.ofHom g) k)

/-- The second map of the Mayer–Vietoris sequence, `i_M + i_Q`. -/
def β (k : ℕ) : HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k ⟶ HS (TopCat.of (DMC f g)) k :=
  biprod.desc (hs (TopCat.ofHom (ofMMap f g)) k) (hs (TopCat.ofHom (ofQMap f g)) k)

/-- The connecting map `H_k(W) → H_{k-1}(A)`. -/
def δ (k m : ℕ) (h : m + 1 = k) : HS (TopCat.of (DMC f g)) k ⟶ HS (TopCat.of A) m :=
  TopCat.mayerVietorisδ Rz (X := TopCat.of (DMC f g)) isOpen_U isOpen_V U_union_V k m h ≫
    (hsIsoOfHEq heqA m).hom

/-- The isomorphism on the middle terms. -/
def eMid (k : ℕ) : HS (TopCat.of (U f g)) k ⊞ HS (TopCat.of (V f g)) k ≅
    HS (TopCat.of M) k ⊞ HS (TopCat.of Q) k :=
  biprod.mapIso (hsIsoOfHEq heqM k) (hsIsoOfHEq heqQ k)

theorem comm_α (k : ℕ) :
    SSet.mayerVietorisToBiprod Rz
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_left (s := U f g) (t := V f g)))))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_right (s := U f g) (t := V f g))))) k ≫ (eMid f g k).hom =
      (hsIsoOfHEq heqA k).hom ≫ α f g k := by
  apply biprod.hom_ext
  · simp only [eMid, biprod.mapIso_hom, Category.assoc, biprod.map_fst, α, biprod.lift_fst,
      SSet.mayerVietorisToBiprod_fst_assoc, hsIsoOfHEq_hom]
    rw [hs_comp, hs_comp]
    exact congrArg (fun a ↦ hs (TopCat.ofHom a) k) (retM_comp_inclusion (f := f) (g := g))
  · simp only [eMid, biprod.mapIso_hom, Category.assoc, biprod.map_snd, α, biprod.lift_snd,
      SSet.mayerVietorisToBiprod_snd_assoc, hsIsoOfHEq_hom, Preadditive.neg_comp,
      Preadditive.comp_neg, neg_inj]
    rw [hs_comp, hs_comp]
    exact congrArg (fun a ↦ hs (TopCat.ofHom a) k) (retQ_comp_inclusion (f := f) (g := g))

theorem comm_β (k : ℕ) :
    SSet.mayerVietorisFromBiprod Rz (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
        (U f g)))) (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V f g)))) k =
      (eMid f g k).hom ≫ β f g k := by
  apply biprod.hom_ext'
  · simp only [eMid, biprod.mapIso_hom, SSet.inl_mayerVietorisFromBiprod, β, biprod.inl_map_assoc,
      biprod.inl_desc, hsIsoOfHEq_hom]
    rw [hs_comp]
    refine hs_eq_of_homotopic ?_ k
    exact (ContinuousMap.Homotopic.refl (ContinuousMap.subtypeVal (U f g))).comp
      ⟨homotopyM (f := f) (g := g)⟩
  · simp only [eMid, biprod.mapIso_hom, SSet.inr_mayerVietorisFromBiprod, β, biprod.inr_map_assoc,
      biprod.inr_desc, hsIsoOfHEq_hom]
    rw [hs_comp]
    refine hs_eq_of_homotopic ?_ k
    exact (ContinuousMap.Homotopic.refl (ContinuousMap.subtypeVal (V f g))).comp
      ⟨homotopyQ (f := f) (g := g)⟩

/-- The Mayer–Vietoris first map of the cover. -/
abbrev toBi (k : ℕ) := SSet.mayerVietorisToBiprod Rz
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_left (s := U f g) (t := V f g)))))
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
    (Set.inter_subset_right (s := U f g) (t := V f g))))) k

/-- The Mayer–Vietoris second map of the cover. -/
abbrev fromBi (k : ℕ) := SSet.mayerVietorisFromBiprod Rz
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U f g))))
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V f g)))) k

/-- The Mayer–Vietoris connecting map of the cover. -/
abbrev δ' (k m : ℕ) (h : m + 1 = k) :=
  TopCat.mayerVietorisδ Rz (X := TopCat.of (DMC f g)) isOpen_U isOpen_V U_union_V k m h

theorem α_eq (k : ℕ) : α f g k = (hsIsoOfHEq heqA k).inv ≫ toBi f g k ≫ (eMid f g k).hom := by
  rw [comm_α, Iso.inv_hom_id_assoc]

theorem β_eq (k : ℕ) : β f g k = (eMid f g k).inv ≫ fromBi f g k := by
  rw [show fromBi f g k = _ from comm_β f g k, Iso.inv_hom_id_assoc]

theorem α_β (k : ℕ) : α f g k ≫ β f g k = 0 := by
  rw [α_eq, β_eq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [show toBi f g k ≫ fromBi f g k = 0 from SSet.mayerVietorisToBiprod_fromBiprod Rz
      ((TopCat.commSq_ofHom_inter (U f g) (V f g)).map TopCat.toSSet) k]
  simp

theorem δ_α (k m : ℕ) (h : m + 1 = k) : δ f g k m h ≫ α f g m = 0 := by
  rw [α_eq, δ]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [TopCat.mayerVietorisδ_toBiprod_assoc Rz (X := TopCat.of (DMC f g)) isOpen_U isOpen_V
    U_union_V k m h]
  simp

theorem β_δ (k m : ℕ) (h : m + 1 = k) : β f g k ≫ δ f g k m h = 0 := by
  rw [β_eq, δ]
  simp only [Category.assoc]
  have := TopCat.mayerVietorisFromBiprod_δ_assoc Rz (X := TopCat.of (DMC f g)) isOpen_U isOpen_V
    U_union_V k m h ((hsIsoOfHEq heqA m).hom)
  erw [this]
  simp

/-- **Exactness at `H_k(M) ⊕ H_k(Q)`.** -/
theorem exact₂ (k : ℕ) : (ShortComplex.mk _ _ (α_β f g k)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (TopCat.mayerVietoris_exact₂ Rz
    (X := TopCat.of (DMC f g)) isOpen_U isOpen_V U_union_V k)
  exact ShortComplex.isoMk (hsIsoOfHEq heqA k) (eMid f g k) (Iso.refl _) (comm_α f g k).symm
    (by simp [comm_β])

/-- **Exactness at `H_k(W)`.** -/
theorem exact₃ (k m : ℕ) (h : m + 1 = k) : (ShortComplex.mk _ _ (β_δ f g k m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (TopCat.mayerVietoris_exact₃ Rz
    (X := TopCat.of (DMC f g)) isOpen_U isOpen_V U_union_V k m h)
  exact ShortComplex.isoMk (eMid f g k) (Iso.refl _) (hsIsoOfHEq heqA m)
    (by simp [comm_β]) (by simp [δ])

/-- **Exactness at `H_m(A)`.** -/
theorem exact₁ (k m : ℕ) (h : m + 1 = k) : (ShortComplex.mk _ _ (δ_α f g k m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (TopCat.mayerVietoris_exact₁ Rz
    (X := TopCat.of (DMC f g)) isOpen_U isOpen_V U_union_V k m h)
  exact ShortComplex.isoMk (Iso.refl _) (hsIsoOfHEq heqA m) (eMid f g m)
    (by simp [δ]) (comm_α f g m).symm

end DMC

end SphericalRips.ModelHom