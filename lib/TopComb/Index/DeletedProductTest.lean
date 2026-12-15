module

public import TopComb.Index.Use
public import TopComb.Prescribable.Complex

@[expose] public section

/-!
# The deleted product test for embeddings

For a simplicial complex `K ⊆ Δ_N` (`TopComb.Cx N`), the deleted product `‖K‖²_Δ` is the space
of pairs `(x₁, x₂)` of points of `‖K‖` with disjoint supports (`Z2.DeletedProduct K`), with the
exchange of the two points as the action of `ℤˣ`.

* `Z2.indexLE_deletedProduct`: a continuous map `f : ‖K‖ → ℝ^{k+1}` that separates points with
  disjoint supports gives the odd map `(x₁, x₂) ↦ f(x₁) − f(x₂)` to `ℝ^{k+1} ∖ 0`; so
  `ind ‖K‖²_Δ ≤ k`.
* `Z2.exists_disjoint_supp_eq_of_le_ind`: if `ind ‖K‖²_Δ ≥ d`, every continuous map `‖K‖ → ℝ^d`
  identifies two points with disjoint supports; `Z2.not_injective_of_le_ind`: no such map is
  injective.

This is Proposition 5.4.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext,
Springer, 2003), p. 110.
-/

noncomputable section

open Set Topology

namespace TopComb.Z2

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {N : ℕ} (K : Cx N)

/-- The deleted product `‖K‖²_Δ` of a complex `K ⊆ Δ_N`: the pairs of points of `‖K‖` with
disjoint supports. -/
def DeletedProduct : Type :=
  {p : K.space × K.space // Disjoint (supp p.1.val) (supp p.2.val)}

instance : TopologicalSpace (DeletedProduct K) :=
  inferInstanceAs (TopologicalSpace {p : K.space × K.space //
    Disjoint (supp p.1.val) (supp p.2.val)})

variable {K}

/-- The two points of a pair in the deleted product. -/
def DeletedProduct.pt (p : DeletedProduct K) : K.space × K.space :=
  Subtype.val (p := fun q : K.space × K.space => Disjoint (supp q.1.val) (supp q.2.val)) p

theorem DeletedProduct.disjoint (p : DeletedProduct K) :
    Disjoint (supp p.pt.1.val) (supp p.pt.2.val) :=
  Subtype.property (p := fun q : K.space × K.space => Disjoint (supp q.1.val) (supp q.2.val)) p

theorem DeletedProduct.continuous_pt : Continuous (DeletedProduct.pt (K := K)) :=
  continuous_subtype_val

/-- The exchange of the two points. -/
def DeletedProduct.swap (p : DeletedProduct K) : DeletedProduct K :=
  (⟨p.pt.swap, p.disjoint.symm⟩ : {q : K.space × K.space //
    Disjoint (supp q.1.val) (supp q.2.val)})

theorem DeletedProduct.swap_involutive : Function.Involutive (DeletedProduct.swap (K := K)) :=
  fun _ => rfl

theorem DeletedProduct.continuous_swap : Continuous (DeletedProduct.swap (K := K)) :=
  (_root_.continuous_swap.comp DeletedProduct.continuous_pt).subtype_mk _

variable (K) in
instance : MulAction ℤˣ (DeletedProduct K) :=
  ofInvolution DeletedProduct.swap DeletedProduct.swap_involutive

variable (K) in
instance : ContinuousConstSMul ℤˣ (DeletedProduct K) :=
  continuousConstSMul_ofInvolution DeletedProduct.swap_involutive DeletedProduct.continuous_swap

theorem DeletedProduct.pt_neg_one_smul (p : DeletedProduct K) :
    ((-1 : ℤˣ) • p).pt = p.pt.swap := by
  rw [ofInvolution_neg_one_smul DeletedProduct.swap_involutive]
  rfl

/-- Two points of `‖K‖` with disjoint supports are distinct: supports of points of `Δ_N` are
nonempty. -/
theorem ne_of_disjoint_supp {x y : K.space} (h : Disjoint (supp x.val) (supp y.val)) : x ≠ y := by
  rintro rfl
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex (⟨x.2.1, x.2.2.1⟩ : x.val ∈ Simplex N)
  exact Finset.disjoint_left.1 h hv hv

instance : IsCancelSMul ℤˣ (DeletedProduct K) :=
  isCancelSMul_of_ne fun p h => ne_of_disjoint_supp p.disjoint (by
    have := congrArg Prod.fst ((congrArg DeletedProduct.pt h).symm.trans p.pt_neg_one_smul)
    exact this)

/-- **The deleted product test map**: if `f : ‖K‖ → ℝ^{k+1}` separates points with disjoint
supports, then `(x₁, x₂) ↦ f(x₁) − f(x₂)` is an odd map to `ℝ^{k+1} ∖ 0`, so
`ind ‖K‖²_Δ ≤ k`. -/
theorem indexLE_deletedProduct {k : ℕ} (f : C(K.space, E (k + 1)))
    (hf : ∀ x y : K.space, Disjoint (supp x.val) (supp y.val) → f x ≠ f y) :
    IndexLE (DeletedProduct K) k := by
  have hc : Continuous fun p : DeletedProduct K => p.pt := DeletedProduct.continuous_pt
  refine indexLE_of_forall_ne_zero (f := fun p => fun i => f p.pt.1 i - f p.pt.2 i)
    (continuous_pi fun i => ((PiLp.continuous_apply 2 _ i).comp
      (f.continuous.comp (continuous_fst.comp hc))).sub ((PiLp.continuous_apply 2 _ i).comp
        (f.continuous.comp (continuous_snd.comp hc)))) (fun p => ?_) (fun p h => ?_)
  · rw [p.pt_neg_one_smul]
    ext i
    simp
  · refine hf _ _ p.disjoint (PiLp.ext fun i => ?_)
    have := congrFun h i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact this

/-- **Proposition 5.4.1** of J. Matoušek, *Using the Borsuk–Ulam Theorem*: if
`ind ‖K‖²_Δ ≥ d`, then every continuous map `f : ‖K‖ → ℝ^d` identifies two points with disjoint
supports. -/
theorem exists_disjoint_supp_eq_of_le_ind {d : ℕ}
    (h : (d : WithBot ℕ∞) ≤ ind (DeletedProduct K)) (f : C(K.space, E d)) :
    ∃ x y : K.space, Disjoint (supp x.val) (supp y.val) ∧ f x = f y := by
  rcases d with _ | k
  · have hne : Nonempty (DeletedProduct K) := by
      by_contra he
      have : IsEmpty (DeletedProduct K) := not_nonempty_iff.mp he
      rw [ind_eq_bot_iff.mpr this] at h
      exact absurd h (by simp)
    obtain ⟨p⟩ := hne
    exact ⟨p.pt.1, p.pt.2, p.disjoint, Subsingleton.elim _ _⟩
  · by_contra hcon
    push Not at hcon
    have hle := ind_le_iff.mpr (indexLE_deletedProduct f hcon)
    have := h.trans hle
    norm_cast at this
    omega

/-- **Proposition 5.4.1** of J. Matoušek, *Using the Borsuk–Ulam Theorem*, last sentence: if
`ind ‖K‖²_Δ ≥ d`, no continuous map `‖K‖ → ℝ^d` is injective. -/
theorem not_injective_of_le_ind {d : ℕ} (h : (d : WithBot ℕ∞) ≤ ind (DeletedProduct K))
    (f : C(K.space, E d)) : ¬ Function.Injective f := fun hf => by
  obtain ⟨x, y, hxy, he⟩ := exists_disjoint_supp_eq_of_le_ind h f
  exact ne_of_disjoint_supp hxy (hf he)

end TopComb.Z2
