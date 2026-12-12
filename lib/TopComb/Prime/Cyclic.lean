module

public import TopComb.Prime.Regular
public import TopComb.Prime.Volovikov

@[expose] public section

/-!
# Dold's theorem for `ℤ/p` acting by cyclic shift

For `p` prime, the cyclic group `ℤ/p = ⟨(0 1 ⋯ p−1)⟩ ≤ 𝔖_p` acts on `W_p^{⊕D}` by shifting the
`p` columns, and freely on `W_p^{⊕D} ∖ 0`. Dold's theorem says that a `((p−1)D − 1)`-connected
space with a continuous `ℤ/p`-action has no `ℤ/p`-map to `W_p^{⊕D} ∖ 0`; equivalently, every
`ℤ/p`-map to `W_p^{⊕D}` has a zero. This is the form of Dold's theorem used in
P. V. M. Blagojević, F. Frick, G. M. Ziegler, *Barycenters of points that are constrained to a
polytope skeleton* (arXiv:1411.4417, Lemma 4), for `G = ℤ/p` and `V = W_p^{⊕D}`.

The proof applies `volovikovInput_prime` to the subgroup `Subgroup.zpowers (finRotate p)`: it is
commutative, its elements satisfy `h ^ p = 1` (it has order `p`), and it acts transitively on
`Fin p`, so it has no fixed point on the sphere `S(W_p^{⊕D})` (`exists_tupAct_ne_of_transitive`).
A map to `W_p^{⊕D} ∖ 0` is normalized to the sphere, as in `not_isNConnected_of_map_Wne`.

* `not_isNConnected_of_cyclic_map_Wne`: no `ℤ/p`-map to `W_p^{⊕D} ∖ 0`;
* `exists_eq_zero_of_cyclic_map`: every `ℤ/p`-map to `W_p^{⊕D}` has a zero.
-/

noncomputable section

namespace TopComb

/-- The powers of the rotation `(0 1 ⋯ p−1)` act transitively on `Fin p`, for `p ≥ 2`. -/
theorem exists_mem_zpowers_finRotate_apply_eq {p : ℕ} (hp : 2 ≤ p) (i j : Fin p) :
    ∃ h ∈ Subgroup.zpowers (finRotate p), h i = j := by
  have hsupp := support_finRotate_of_le hp
  have hi : (finRotate p) i ≠ i := Equiv.Perm.mem_support.1 (by simp [hsupp])
  have hj : (finRotate p) j ≠ j := Equiv.Perm.mem_support.1 (by simp [hsupp])
  obtain ⟨k, hk⟩ := (isCycle_finRotate_of_le hp).exists_pow_eq hi hj
  exact ⟨finRotate p ^ k, Subgroup.npow_mem_zpowers _ k, hk⟩

/-- Every element `h` of the cyclic group `⟨(0 1 ⋯ p−1)⟩ ≤ 𝔖_p` satisfies `h ^ p = 1`. -/
theorem pow_eq_one_of_mem_zpowers_finRotate {p : ℕ} (hp : 2 ≤ p) {h : Equiv.Perm (Fin p)}
    (hh : h ∈ Subgroup.zpowers (finRotate p)) : h ^ p = 1 := by
  have h1 := pow_card_eq_one' (G := Subgroup.zpowers (finRotate p)) (x := ⟨h, hh⟩)
  rw [natCard_zpowers_finRotate hp] at h1
  simpa using congrArg Subtype.val h1

/-- **Dold's theorem for `ℤ/p` acting by cyclic shift** (the form of arXiv:1411.4417, Lemma 4,
for `G = ℤ/p` and `V = W_p^{⊕D}`): for `p` prime, a `((p−1)D − 1)`-connected space with a
continuous action of `ℤ/p = ⟨(0 1 ⋯ p−1)⟩` has no `ℤ/p`-map to `W_p^{⊕D} ∖ 0`. -/
theorem not_isNConnected_of_cyclic_map_Wne {p D : ℕ} (hp : p.Prime) {X : Type}
    [TopologicalSpace X] [MulAction (Subgroup.zpowers (finRotate p)) X]
    [ContinuousConstSMul (Subgroup.zpowers (finRotate p)) X] {g : X → Fin p → Fin D → ℝ}
    (hg : Continuous g) (hgW : ∀ x, g x ∈ Wne p D)
    (hge : ∀ (h : Subgroup.zpowers (finRotate p)) (x : X),
      g (h • x) = tupAct (h : Equiv.Perm (Fin p)) (g x)) :
    ¬ TopologicalSpace.IsNConnected ((p - 1) * D - 1) X := by
  intro hconn
  have hcomm : ∀ a ∈ Subgroup.zpowers (finRotate p), ∀ b ∈ Subgroup.zpowers (finRotate p),
      a * b = b * a := by
    rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩
    exact (Commute.zpow_zpow_self (finRotate p) m n).eq
  refine volovikovInput_prime hp D p hp _ hcomm
    (fun h hh => pow_eq_one_of_mem_zpowers_finRotate hp.two_le hh)
    (fun y hy => exists_tupAct_ne_of_transitive
      (exists_mem_zpowers_finRotate_apply_eq hp.two_le) hy) X hconn
    (normalize ∘ g) (continuousOn_normalize.comp_continuous hg hgW)
    (fun x => normalize_mem_SW (hgW x)) ?_
  intro h x
  simp only [Function.comp_apply]
  rw [hge, normalize_tupAct]

/-- **Dold's theorem for `ℤ/p` acting by cyclic shift**, zero form (arXiv:1411.4417, Lemma 4,
for `G = ℤ/p` and `V = W_p^{⊕D}`): for `p` prime, every `ℤ/p`-map from a `((p−1)D − 1)`-connected
space with a continuous `ℤ/p`-action to `W_p^{⊕D}` has a zero. -/
theorem exists_eq_zero_of_cyclic_map {p D : ℕ} (hp : p.Prime) {X : Type}
    [TopologicalSpace X] [MulAction (Subgroup.zpowers (finRotate p)) X]
    [ContinuousConstSMul (Subgroup.zpowers (finRotate p)) X] {g : X → Fin p → Fin D → ℝ}
    (hg : Continuous g) (hgW : ∀ x, g x ∈ W p D)
    (hge : ∀ (h : Subgroup.zpowers (finRotate p)) (x : X),
      g (h • x) = tupAct (h : Equiv.Perm (Fin p)) (g x))
    (hconn : TopologicalSpace.IsNConnected ((p - 1) * D - 1) X) : ∃ x, g x = 0 := by
  by_contra h0
  push Not at h0
  exact not_isNConnected_of_cyclic_map_Wne hp hg (fun x => ⟨hgW x, h0 x⟩) hge hconn

end TopComb

end
