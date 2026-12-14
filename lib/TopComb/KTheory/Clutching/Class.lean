module

public import TopComb.KTheory.Clutching.Idempotent
public import TopComb.KTheory.Pull

@[expose] public section

/-!
# The K-theory class of an idempotent family

An idempotent family `e` has the class of the orthogonal projection family with the same ranges
(`IdemFamily.kaplansky`), transported to `Fin N`. This class is an additive invariant in the sense
of `IdemFamily.IsAddInvariant`; hence families with the same class in that sense, in particular
algebraically equivalent ones, have equal classes in `K`. It is multiplicative on Kronecker
products and natural under pullback.

* `TopComb.KTheory.IdemFamily.toK`;
* `TopComb.KTheory.IdemFamily.isAddInvariant_toK`, `IdemFamily.SameClass.toK_eq`,
  `IdemFamily.Equivalent.toK_eq`;
* `IdemFamily.toK_blockDiag`, `IdemFamily.toK_kron`, `IdemFamily.toK_comp`,
  `IdemFamily.toK_ofProj`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix
open scoped Kronecker

variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace IdemFamily

/-- The family of projections of an idempotent family, transported to `Fin (card ι)`. -/
def toProj (e : IdemFamily Z ι) : Proj Z (Fintype.card ι) :=
  Proj.ofReindex (Fintype.equivFin ι) (fun z => e.kaplansky z) e.kaplansky.continuous
    e.kaplansky.mul_self e.kaplansky_conjTranspose

/-- The class of an idempotent family in `K Z`. -/
def toK (e : IdemFamily Z ι) : K Z := e.toProj.toK

theorem mvnEquiv_toProj (e : IdemFamily Z ι) : MvNEquiv (fun z => e.kaplansky z) e.toProj :=
  Proj.mvnEquiv_ofReindex _ _ _ _ _

/-- The class is computed by any family of projections equivalent to the Kaplansky projection. -/
theorem toK_eq_of_mvnEquiv {N : ℕ} (e : IdemFamily Z ι) (P : Proj Z N)
    (h : MvNEquiv (fun z => e.kaplansky z) P) : e.toK = P.toK :=
  Proj.toK_eq_of_mvnEquiv ((mvnEquiv_toProj e).symm.trans h)

/-- An idempotent family whose values are self-adjoint is its own Kaplansky projection. -/
theorem toK_eq_of_selfAdjoint {N : ℕ} (e : IdemFamily Z ι) (he : ∀ z, (e z)ᴴ = e z)
    (P : Proj Z N) (h : MvNEquiv (fun z => e z) P) : e.toK = P.toK := by
  refine toK_eq_of_mvnEquiv e P ?_
  rw [kaplansky_eq_self e he]
  exact h

/-- The idempotent family of a family of projections. -/
def ofProj {N : ℕ} (P : Proj Z N) : IdemFamily Z (Fin N) := ⟨P.toFun, P.mul_self⟩

theorem toK_ofProj {N : ℕ} (P : Proj Z N) : (ofProj P).toK = P.toK :=
  toK_eq_of_selfAdjoint _ P.conjTranspose_eq P (Proj.mvnEquiv_refl P)

theorem kapProj_fromBlocks (a : Matrix ι ι ℂ) (d : Matrix κ κ ℂ) :
    kapProj (fromBlocks a 0 0 d) = fromBlocks (kapProj a) 0 0 (kapProj d) := by
  have hsub : ∀ (A A' : Matrix ι ι ℂ) (D D' : Matrix κ κ ℂ),
      fromBlocks A 0 0 D - fromBlocks A' 0 0 D' = fromBlocks (A - A') 0 0 (D - D') :=
    fun A A' D D' => by simp [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  have hW : kapW (fromBlocks a 0 0 d) = fromBlocks (kapW a) 0 0 (kapW d) := by
    simp only [kapW, fromBlocks_conjTranspose, conjTranspose_zero, hsub, fromBlocks_multiply,
      ← fromBlocks_one, fromBlocks_add]
    simp
  have hinv : (fromBlocks (kapW a) 0 0 (kapW d))⁻¹ = fromBlocks (kapW a)⁻¹ 0 0 (kapW d)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      simp [fromBlocks_multiply, inv_mul_of_det_ne_zero (kapW_det_ne_zero a),
        inv_mul_of_det_ne_zero (kapW_det_ne_zero d)])
  simp [kapProj, hW, hinv, fromBlocks_conjTranspose, fromBlocks_multiply]

theorem toK_blockDiag (e : IdemFamily Z ι) (f : IdemFamily Z κ) :
    (e.blockDiag f).toK = e.toK + f.toK := by
  rw [toK, toK, toK, ← Proj.toK_blockSum]
  refine Proj.toK_eq_of_mvnEquiv ?_
  refine (mvnEquiv_toProj _).symm.trans ?_
  have h : MvNEquiv (fun z => (e.blockDiag f).kaplansky z)
      (fun z => fromBlocks (e.kaplansky z) 0 0 (f.kaplansky z)) := by
    have := (mvnEquiv_toProj e).refl.fromBlocks (mvnEquiv_toProj f).refl
    refine this.congr_left fun z => ?_
    simp [kapProj_fromBlocks]
  exact h.trans (((mvnEquiv_toProj e).fromBlocks (mvnEquiv_toProj f)).trans
    (Proj.mvnEquiv_fromBlocks _ _))

theorem toK_zero : (IdemFamily.zero Z ι).toK = 0 := by
  rw [toK_eq_of_selfAdjoint _ (fun z => by simp) (Proj.zero Z (Fintype.card ι)),
    Proj.toK_zero]
  have h := Proj.mvnEquiv_ofReindex (X := Z) (Fintype.equivFin ι) (fun _ => (0 : Matrix ι ι ℂ))
    continuous_const (fun _ => by simp) (fun _ => by simp)
  refine h.congr_right fun z => ?_
  simp [Proj.ofReindex_apply]

theorem homotopic_toProj {e e' : IdemFamily Z ι} (h : e.Homotopic e') :
    e.toProj.Homotopic e'.toProj := by
  obtain ⟨H, h0, h1⟩ := h
  refine ⟨H.toProj, fun z => ?_, fun z => ?_⟩
  · simp only [toProj, Proj.ofReindex_apply, kaplansky_apply]; rw [h0]
  · simp only [toProj, Proj.ofReindex_apply, kaplansky_apply]; rw [h1]

/-- The class in `K` is an additive invariant of idempotent families. -/
theorem isAddInvariant_toK [CompactSpace Z] :
    IsAddInvariant (Z := Z) (M := K Z) (fun e => e.toK) where
  homotopic h := Proj.Homotopic.toK_eq (homotopic_toProj h)
  blockDiag e f := toK_blockDiag e f
  zero := toK_zero

theorem SameClass.toK_eq [CompactSpace Z] {e : IdemFamily Z ι} {e' : IdemFamily Z κ}
    (h : e.SameClass e') : e.toK = e'.toK :=
  h (K Z) (fun e => e.toK) isAddInvariant_toK

theorem Equivalent.toK_eq [CompactSpace Z] {e : IdemFamily Z ι} {e' : IdemFamily Z κ}
    (h : e.Equivalent e') : e.toK = e'.toK :=
  h.sameClass.toK_eq

theorem Homotopic.toK_eq [CompactSpace Z] {e e' : IdemFamily Z ι} (h : e.Homotopic e') :
    e.toK = e'.toK :=
  h.sameClass.toK_eq

/-! ### Kronecker products and pullbacks -/

/-- The Kronecker product of idempotent families. -/
def kron (e : IdemFamily Z ι) (f : IdemFamily Z κ) : IdemFamily Z (ι × κ) :=
  ⟨⟨fun z => e z ⊗ₖ f z, MvNEquiv.continuous_kronecker e.continuous f.continuous⟩,
    fun z => by simp only [ContinuousMap.coe_mk]; rw [← mul_kronecker_mul, e.mul_self,
      f.mul_self]⟩

@[simp]
theorem kron_apply (e : IdemFamily Z ι) (f : IdemFamily Z κ) (z : Z) :
    e.kron f z = e z ⊗ₖ f z := rfl

theorem Equivalent.kron {e : IdemFamily Z ι} {e' : IdemFamily Z κ} {μ ν : Type} [Fintype μ]
    [DecidableEq μ] [Fintype ν] [DecidableEq ν] {f : IdemFamily Z μ} {f' : IdemFamily Z ν}
    (h : e.Equivalent e') (h' : f.Equivalent f') : (e.kron f).Equivalent (e'.kron f') := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨a', b', hab'⟩ := h'
  refine ⟨⟨fun z => a z ⊗ₖ a' z, MvNEquiv.continuous_kronecker a.continuous a'.continuous⟩,
    ⟨fun z => b z ⊗ₖ b' z, MvNEquiv.continuous_kronecker b.continuous b'.continuous⟩,
    fun z => ⟨?_, ?_⟩⟩
  · simp only [ContinuousMap.coe_mk, kron_apply]
    rw [← mul_kronecker_mul, (hab z).1, (hab' z).1]
  · simp only [ContinuousMap.coe_mk, kron_apply]
    rw [← mul_kronecker_mul, (hab z).2, (hab' z).2]

theorem toK_kron [CompactSpace Z] (e : IdemFamily Z ι) (f : IdemFamily Z κ) :
    (e.kron f).toK = e.toK * f.toK := by
  rw [((equivalent_kaplansky e).kron (equivalent_kaplansky f)).toK_eq,
    show e.toK * f.toK = (e.toProj.kron f.toProj).toK from (Proj.toK_kron _ _).symm]
  refine toK_eq_of_selfAdjoint _ (fun z => ?_) _ ?_
  · simp only [kron_apply]
    rw [conjTranspose_kronecker, kaplansky_conjTranspose, kaplansky_conjTranspose]
  · exact ((mvnEquiv_toProj e).kronecker (mvnEquiv_toProj f)).trans
      (Proj.mvnEquiv_kronecker _ _)

theorem toK_comp (e : IdemFamily Z ι) (g : C(Y, Z)) : (e.comp g).toK = pull g e.toK := by
  rw [toK, toK, pull_toK]
  rfl

theorem toK_one : (IdemFamily.one Z ι).toK = (Fintype.card ι : K Z) := by
  rw [toK_eq_of_selfAdjoint _ (fun z => by simp) (Proj.one Z (Fintype.card ι)),
    Proj.toK_one]
  have h := Proj.mvnEquiv_ofReindex (X := Z) (Fintype.equivFin ι) (fun _ => (1 : Matrix ι ι ℂ))
    continuous_const (fun _ => by simp) (fun _ => by simp)
  refine h.congr_right fun z => ?_
  simp [Proj.ofReindex_apply]

end IdemFamily

end TopComb.KTheory
