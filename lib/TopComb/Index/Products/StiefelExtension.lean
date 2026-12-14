module

public import TopComb.Index.Products.Stiefel
public import TopComb.Basic.AverageGroup

@[expose] public section

/-!
# Equivariant extensions on Stiefel manifolds

A continuous map from a closed subset of a Stiefel manifold, invariant under independent
changes of vector signs, extends equivariantly to the whole manifold: the group `(ℤˣ)^k` acts by
`flip` (`isGroupAct_flip`), and `exists_equivariant_extension_group` applies Tietze's theorem and
averages over the group. This is the extension used for Corollary 3.5 of arXiv:1902.00935.
-/

noncomputable section

open Finset

namespace TopComb.Z2.Stiefel

variable {k n : ℕ}

/-- Changing the signs of a fixed collection of frame vectors is continuous. -/
theorem continuous_flip (T : Finset (Fin k)) : Continuous (flip (n := n) T) := by
  refine (continuous_pi fun i => continuous_pi fun t => ?_).subtype_mk _
  by_cases hi : i ∈ T
  · change Continuous (fun f : Stiefel k n => (if i ∈ T then -f.vec i else f.vec i) t)
    simp only [hi, ↓reduceIte, Pi.neg_apply]
    exact ((continuous_apply t).comp ((continuous_apply i).comp (continuous_vec k n))).neg
  · change Continuous (fun f : Stiefel k n => (if i ∈ T then -f.vec i else f.vec i) t)
    simp only [hi, ↓reduceIte]
    exact (continuous_apply t).comp ((continuous_apply i).comp (continuous_vec k n))

/-- Invariance under each generator implies invariance under every sign change. -/
theorem flip_mem {s : Set (Stiefel k n)}
    (hs : ∀ f ∈ s, ∀ i, f.negAt i ∈ s) {f : Stiefel k n} (hf : f ∈ s)
    (T : Finset (Fin k)) : f.flip T ∈ s := by
  induction T using Finset.induction_on with
  | empty => simpa only [flip_empty] using hf
  | insert i T hi ih => rw [flip_insert hi]; exact hs _ ih i

/-- The frames negated by an element `g` of `(ℤˣ)^k`: those `i` with `g i = -1`. -/
def signSet (g : Fin k → ℤˣ) : Finset (Fin k) := univ.filter fun i => g i ≠ 1

theorem signSet_mulSingle (i : Fin k) : signSet (Pi.mulSingle i (-1)) = {i} := by
  ext l
  by_cases hl : l = i
  · subst l; simp [signSet]
  · simp [signSet, hl]

/-- `(ℤˣ)^k` acts on `V_k(ℝ^n)` by changing the signs of the frame vectors. -/
theorem isGroupAct_flip : IsGroupAct fun g : Fin k → ℤˣ => flip (n := n) (signSet g) where
  one f := ext (funext fun i => by simp [vec_flip, signSet])
  mul g h f := ext <| funext fun i => by
    rcases Int.units_eq_one_or (g i) with hg | hg <;>
      rcases Int.units_eq_one_or (h i) with hh | hh <;>
      simp [vec_flip, signSet, hg, hh]

/-- The sign `∏_{g i = -1} σ i`, the action of `g` on a coordinate with signs `σ`. -/
def signCoeff (σ : Fin k → ℝ) (g : Fin k → ℤˣ) : ℝ := ∏ i ∈ signSet g, σ i

theorem signCoeff_mul {σ : Fin k → ℝ} (hσ : ∀ i, σ i * σ i = 1) (g h : Fin k → ℤˣ) :
    signCoeff σ (g * h) = signCoeff σ g * signCoeff σ h := by
  simp only [signCoeff, signSet, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (g i) with hg | hg <;>
    rcases Int.units_eq_one_or (h i) with hh | hh <;> simp [hg, hh, hσ i]

/-- Equivariant Tietze extension on a closed invariant subset of a Stiefel manifold.
The target coordinates transform by real signs whose squares are one. This is the extension
argument used in Corollary 3.5 of arXiv:1902.00935, a case of
`exists_equivariant_extension_group` for `(ℤˣ)^k`. -/
theorem exists_equivariant_extension {ι : Type*} [Finite ι] {s : Set (Stiefel k n)}
    (hs : IsClosed s) (hsinv : ∀ f ∈ s, ∀ i, f.negAt i ∈ s) (σ : ι → Fin k → ℝ)
    (hσ : ∀ j i, σ j i * σ j i = 1) (F : s → ι → ℝ) (hF : Continuous F)
    (heq : ∀ (f : s) i j,
      F ⟨f.1.negAt i, hsinv _ f.2 i⟩ j = σ j i * F f j) :
    ∃ G : Stiefel k n → ι → ℝ, Continuous G ∧
      (∀ f i j, G (f.negAt i) j = σ j i * G f j) ∧ ∀ f : s, G f.1 = F f := by
  classical
  have := Fintype.ofFinite ι
  have : CompactSpace (Stiefel k n) :=
    inferInstanceAs (CompactSpace (TauCeti.finiteOrthonormalFrame ℝ k n))
  let actV (g : Fin k → ℤˣ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ :=
    LinearMap.pi fun j => signCoeff (σ j) g • LinearMap.proj j
  have hV : IsLinearGroupAct actV :=
    ⟨fun v => funext fun j => by simp [actV, signCoeff, signSet],
     fun g h v => funext fun j => by
      simp [actV, signCoeff_mul (hσ j), mul_assoc]⟩
  have hflip (T : Finset (Fin k)) (f : s) (j : ι) :
      F ⟨f.1.flip T, flip_mem hsinv f.2 T⟩ j = (∏ l ∈ T, σ j l) * F f j := by
    induction T using Finset.induction_on with
    | empty => simp [flip_empty]
    | insert i T hi ih =>
      simp only [flip_insert hi]
      rw [heq ⟨f.1.flip T, flip_mem hsinv f.2 T⟩ i j, ih, prod_insert hi, mul_assoc]
  let f₀ : Stiefel k n → ι → ℝ := fun f => if hf : f ∈ s then F ⟨f, hf⟩ else 0
  have hf₀ (f : s) : f₀ f.1 = F f := by simp [f₀]
  obtain ⟨G, hG, -, hGeq, hGF⟩ := exists_equivariant_extension_group isGroupAct_flip
    (fun _ => continuous_flip _) hV hs (fun g f hf => flip_mem hsinv hf _) (S := ⊤)
    (fun _ _ _ => trivial)
    (f := f₀) (continuousOn_iff_continuous_domRestrict.2 (by
      convert hF using 1; funext f; exact hf₀ f)) (fun _ _ => trivial)
    (fun g f hf => funext fun j => by
      rw [hf₀ ⟨f, hf⟩, hf₀ ⟨_, flip_mem hsinv hf _⟩, hflip (signSet g) ⟨f, hf⟩]
      rfl)
  refine ⟨G, hG, fun f i j => ?_, fun f => (hGF f f.2).trans (hf₀ f)⟩
  have h := congrFun (hGeq (Pi.mulSingle i (-1)) f) j
  rw [signSet_mulSingle] at h
  simpa [negAt, actV, signCoeff, signSet_mulSingle] using h

end TopComb.Z2.Stiefel
