module

public import TopComb.KTheory.Clutching.TwistedPoly

@[expose] public section

/-!
# Pulling back clutching data over the sphere bundle

Atiyah, *K-Theory*, §1.1 and §2.6. For a continuous map `f : Y → X` and a projection family `P`
on `X` (a bundle `V`), the pulled-back family `P ∘ f` describes `f^* V`, whose sphere bundle maps
to that of `V` by `(y, v) ↦ (f y, v)`. Clutching data over `S(V)` pulls back along this map, and
everything is compatible with the constructions over the sphere bundle.

* `TopComb.KTheory.Proj.IsLine.comp`: pullbacks of line bundles are line bundles (the
  functoriality `Proj.comp_id`, `Proj.comp_comp` is in `TopComb.KTheory.Pull`);
* `TopComb.KTheory.Proj.sphereMap`: the map `S(f^* V) → S(V)`, compatible with the fibre
  coordinates (`Proj.vfun_comp_sphereMap`) and with functions from the base
  (`Proj.baseFun_comp_sphereMap`);
* `TopComb.KTheory.Proj.PolyF.comp`, `Proj.Tame.comp`, `Proj.MatPoly.comp`,
  `Proj.MatTame.comp`: polynomial and tame functions pull back to polynomial and tame functions;
* `TopComb.KTheory.SMap.pull`, `TopComb.KTheory.SIso.pull`: pullbacks of injective clutching data
  and of clutching data, with `SIso.cls_pull`: the class of the pullback is the pullback of the
  class along the map of pairs `(D(f^* V), S(f^* V)) → (D(V), S(V))`;
* `TopComb.KTheory.rieszMat_comp`: Riesz projections of families of pencils commute with
  reparametrisation.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {N : ℕ}

namespace Proj

variable {P : Proj X N}

/-- The pullback of a line bundle is a line bundle. -/
theorem IsLine.comp (hP : P.IsLine) (f : C(Y, X)) : (P.comp f).IsLine := fun y => hP (f y)

/-- The map `S(f^* V) → S(V)`, `(y, v) ↦ (f y, v)`. -/
def sphereMap (P : Proj X N) (f : C(Y, X)) : C((P.comp f).sphereBundle, P.sphereBundle) :=
  ⟨fun s => ⟨(f s.1.1, s.1.2), s.2⟩,
    ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

@[simp]
theorem sphereMap_fst (P : Proj X N) (f : C(Y, X)) (s : (P.comp f).sphereBundle) :
    (P.sphereMap f s).1.1 = f s.1.1 := rfl

@[simp]
theorem sphVec_sphereMap (P : Proj X N) (f : C(Y, X)) (s : (P.comp f).sphereBundle) :
    sphVec (P.sphereMap f s) = sphVec s := rfl

theorem baseFun_comp_sphereMap (P : Proj X N) (f : C(Y, X)) (g : C(X, ℂ)) :
    (P.baseFun g).comp (P.sphereMap f) = (P.comp f).baseFun (g.comp f) := rfl

theorem vfun_comp_sphereMap (P : Proj X N) (f : C(Y, X)) (i : Fin N) :
    (P.vfun i).comp (P.sphereMap f) = (P.comp f).vfun i := rfl

theorem vhat_comp_sphereMap (P : Proj X N) (f : C(Y, X)) (o : Option (Fin N)) :
    (P.vhat o).comp (P.sphereMap f) = (P.comp f).vhat o := by
  cases o <;> rfl

theorem vprod_comp_sphereMap (P : Proj X N) (f : C(Y, X)) {m : ℕ} (γ : Fin m → Fin N) :
    (P.vprod γ).comp (P.sphereMap f) = (P.comp f).vprod γ := by
  ext s
  simp [vprod, ContinuousMap.coe_prod, Finset.prod_apply]

/-- Polynomials in the fibre coordinate pull back to polynomials of the same degree. -/
theorem PolyF.comp {d : ℕ} {F : C(P.sphereBundle, ℂ)} (h : P.PolyF d F) (f : C(Y, X)) :
    (P.comp f).PolyF d (F.comp (P.sphereMap f)) := by
  induction d generalizing F with
  | zero =>
    obtain ⟨g, rfl⟩ := h
    exact ⟨g.comp f, rfl⟩
  | succ d ih =>
    obtain ⟨fo, hfo, rfl⟩ := h
    refine ⟨fun o => (fo o).comp (P.sphereMap f), fun o => ih (hfo o), ?_⟩
    ext s
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.mul_apply]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← vhat_comp_sphereMap P f o]
    rfl

/-- Tame functions pull back to tame functions of the same order. -/
theorem Tame.comp {m : ℕ} {F : C(P.sphereBundle, ℂ)} (h : P.Tame m F) (f : C(Y, X)) :
    (P.comp f).Tame m (F.comp (P.sphereMap f)) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun γ => ?_⟩
  have e : F.comp (P.sphereMap f) * (P.comp f).vprod γ = (F * P.vprod γ).comp (P.sphereMap f) := by
    rw [← vprod_comp_sphereMap]
    rfl
  rw [e]
  exact (hd γ).comp f

theorem MatPoly.comp {d : ℕ} {k n : Type} {W : C(P.sphereBundle, Matrix k n ℂ)}
    (h : P.MatPoly d W) (f : C(Y, X)) : (P.comp f).MatPoly d (W.comp (P.sphereMap f)) :=
  fun a b => (h a b).comp f

theorem MatTame.comp {m : ℕ} {k n : Type} {W : C(P.sphereBundle, Matrix k n ℂ)}
    (h : P.MatTame m W) (f : C(Y, X)) : (P.comp f).MatTame m (W.comp (P.sphereMap f)) :=
  fun a b => (h a b).comp f

/-- The map `D(f^* V) → D(V)`, `(y, v) ↦ (f y, v)`. -/
def discMap (P : Proj X N) (f : C(Y, X)) : C((P.comp f).discBundle, P.discBundle) :=
  ⟨fun d => ⟨(f d.1.1, d.1.2), d.2⟩,
    ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem discMap_mem_discRel (P : Proj X N) (f : C(Y, X)) :
    ∀ d ∈ (P.comp f).discRel, P.discMap f d ∈ P.discRel := fun _ h => h

end Proj

namespace SMap

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The pullback of injective clutching data along `f : Y → X`. -/
def pull (A : SMap P ι κ) (f : C(Y, X)) : SMap (P.comp f) ι κ where
  q := A.q.comp f
  W := A.W.comp (P.sphereMap f)
  q_mul_self y := A.q_mul_self (f y)
  q_conjTranspose y := A.q_conjTranspose (f y)
  q_mul_W s := A.q_mul_W (P.sphereMap f s)
  isUnit s := A.isUnit (P.sphereMap f s)
  trace_q y := A.trace_q (f y)

@[simp]
theorem pull_q (A : SMap P ι κ) (f : C(Y, X)) (y : Y) : (A.pull f).q y = A.q (f y) := rfl

@[simp]
theorem pull_W (A : SMap P ι κ) (f : C(Y, X)) (s : (P.comp f).sphereBundle) :
    (A.pull f).W s = A.W (P.sphereMap f s) := rfl

end SMap

namespace SIso

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The pullback of clutching data along `f : Y → X`. -/
def pull (L : SIso P ι κ) (f : C(Y, X)) : SIso (P.comp f) ι κ where
  p := L.p.comp f
  q := L.q.comp f
  U := L.U.comp (P.sphereMap f)
  p_mul_self y := L.p_mul_self (f y)
  p_conjTranspose y := L.p_conjTranspose (f y)
  q_mul_self y := L.q_mul_self (f y)
  q_conjTranspose y := L.q_conjTranspose (f y)
  U_left s := L.U_left (P.sphereMap f s)
  U_right s := L.U_right (P.sphereMap f s)

@[simp]
theorem pull_p (L : SIso P ι κ) (f : C(Y, X)) (y : Y) : (L.pull f).p y = L.p (f y) := rfl

@[simp]
theorem pull_q (L : SIso P ι κ) (f : C(Y, X)) (y : Y) : (L.pull f).q y = L.q (f y) := rfl

@[simp]
theorem pull_U (L : SIso P ι κ) (f : C(Y, X)) (s : (P.comp f).sphereBundle) :
    (L.pull f).U s = L.U (P.sphereMap f s) := rfl

/-- The class of the pullback is the pullback of the class along
`(D(f^* V), S(f^* V)) → (D(V), S(V))`. -/
theorem cls_pull (L : SIso P ι κ) (f : C(Y, X)) :
    (L.pull f).cls = KRel.pull (P.discMap f) (P.discMap_mem_discRel f) L.cls := by
  rw [cls, cls, KRel.pull_cls]
  rfl

end SIso

namespace SMap

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem toSIso_pull (A : SMap P ι κ) (f : C(Y, X)) : (A.pull f).toSIso = A.toSIso.pull f := rfl

theorem cls_pull (A : SMap P ι κ) (f : C(Y, X)) :
    (A.pull f).cls = KRel.pull (P.discMap f) (P.discMap_mem_discRel f) A.cls :=
  A.toSIso.cls_pull f

end SMap

section Riesz

variable {α : Type} [Fintype α] [DecidableEq α] {Z W : Type} [TopologicalSpace Z]
  [TopologicalSpace W]

/-- Riesz projections of a family of pencils commute with reparametrisation. -/
theorem rieszMat_comp (a b : C(Z, Matrix α α ℂ)) (g : C(W, Z)) (w : W) :
    rieszMat (a.comp g) (b.comp g) w = rieszMat a b (g w) := rfl

end Riesz

end TopComb.KTheory
