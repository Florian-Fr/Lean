module

public import Trapezoid.Regular
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

/-! # The configuration-to-frame map of a regular map

Cohen–Handel's observation in Section 3 of arXiv:2109.05985: evaluation of a `k`-regular map
on an ordered configuration gives a continuous permutation-equivariant map to independent frames.
-/

noncomputable section
namespace Trapezoid

/-- The ordered configuration space `F_k(ℝ^d)` of Section 3 of arXiv:2109.05985. -/
abbrev OrderedConfiguration (k d : ℕ) := {x : Fin k → E d // Function.Injective x}

/-- The space `V_k(ℝ^n)` of linearly independent frames in Section 3 of arXiv:2109.05985. -/
abbrev IndependentFrame (k n : ℕ) := {v : Fin k → E n // LinearIndependent ℝ v}

variable {k d n : ℕ}

/-- Permutations act on configurations by reindexing with the inverse permutation. -/
instance : MulAction (Equiv.Perm (Fin k)) (OrderedConfiguration k d) where
  smul σ x := ⟨x.1 ∘ σ.symm, x.2.comp σ.symm.injective⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- Permutations act on independent frames by the same reindexing. -/
instance : MulAction (Equiv.Perm (Fin k)) (IndependentFrame k n) where
  smul σ v := ⟨v.1 ∘ σ.symm, v.2.comp σ.symm σ.symm.injective⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

instance : ContinuousConstSMul (Equiv.Perm (Fin k)) (OrderedConfiguration k d) where
  continuous_const_smul σ :=
    (continuous_pi fun i => (continuous_apply (σ.symm i)).comp
      (continuous_subtype_val : Continuous fun x : OrderedConfiguration k d => x.1)).subtype_mk _

instance : ContinuousConstSMul (Equiv.Perm (Fin k)) (IndependentFrame k n) where
  continuous_const_smul σ :=
    (continuous_pi fun i => (continuous_apply (σ.symm i)).comp
      (continuous_subtype_val : Continuous fun v : IndependentFrame k n => v.1)).subtype_mk _

/-- Evaluation on configurations, as in Cohen–Handel's observation in Section 3 of
arXiv:2109.05985. Regularity makes the image a linearly independent frame. -/
def IsKRegular.frameMap {f : E d → E n} (hf : IsKRegular k f) :
    C(OrderedConfiguration k d, IndependentFrame k n) where
  toFun x := ⟨f ∘ x.1, hf.2 x.1 x.2⟩
  continuous_toFun :=
    (continuous_pi fun i => hf.1.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

@[simp]
theorem IsKRegular.frameMap_apply {f : E d → E n} (hf : IsKRegular k f)
    (x : OrderedConfiguration k d) (i : Fin k) :
    (hf.frameMap x).1 i = f (x.1 i) := rfl

/-- The configuration-to-frame map commutes with permutations, as in Section 3 of
arXiv:2109.05985. -/
@[simp]
theorem IsKRegular.frameMap_smul {f : E d → E n} (hf : IsKRegular k f)
    (σ : Equiv.Perm (Fin k)) (x : OrderedConfiguration k d) :
    hf.frameMap (σ • x) = σ • hf.frameMap x := rfl

/-- Cohen–Handel's observation, Section 3 of arXiv:2109.05985: a `k`-regular map induces
a continuous `𝔖_k`-equivariant map from ordered configurations to linearly independent frames,
given by applying the original map to each coordinate (F. R. Cohen and D. Handel, *k-regular
embeddings of the plane*, Proc. Amer. Math. Soc. 72 (1978)). -/
theorem cohen_handel {f : E d → E n} (hf : IsKRegular k f) :
    ∃ F : C(OrderedConfiguration k d, IndependentFrame k n),
      (∀ x i, (F x).1 i = f (x.1 i)) ∧
        ∀ (σ : Equiv.Perm (Fin k)) x, F (σ • x) = σ • F x :=
  ⟨hf.frameMap, fun _ _ => rfl, hf.frameMap_smul⟩

end Trapezoid
