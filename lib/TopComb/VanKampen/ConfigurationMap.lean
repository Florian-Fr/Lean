module

public import TopComb.HW.OddSphereMap
public import TopComb.Basic.Rep

@[expose] public section

/-!
# The configuration space of two points and the simplicial deleted product

Let `K` be a complex of dimension at most `n`. The map `Conf₂ |K| → Π_2^{(n,n)}(K)` that sends
`(x, y)` to `((x - y)⁺ / c, (y - x)⁺ / c)`, where `c = ∑ (x - y)⁺ = ∑ (y - x)⁺ > 0`, is
continuous and equivariant for the exchange of the two points (`deletedPair`); its two points have
disjoint supports contained in the supports of `x` and `y`. Together with the inclusion of the
simplicial deleted product into the configuration space it shows that there is an odd map
`Conf₂ |K| → S^{d-1}` if and only if there is an `𝔖₂`-map `Π_2^{(n,n)}(K) → S(W_2^{⊕d})`
(`oddSphereMap_iff_exists_srMap`).
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

variable {N n d : ℕ} {K : Cx N}

/-- The mass of the positive part of `x - y`. -/
def posMass (x y : Fin (N + 1) → ℝ) : ℝ := ∑ v, max (x v - y v) 0

theorem posMass_comm {x y : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (hy : y ∈ Simplex N) :
    posMass x y = posMass y x := by
  have h : ∀ a b : ℝ, max (a - b) 0 - max (b - a) 0 = a - b := fun a b => by
    rcases le_total a b with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      ring
  rw [← sub_eq_zero, posMass, posMass, ← sum_sub_distrib, sum_congr rfl fun v _ => h (x v) (y v),
    sum_sub_distrib, hx.2, hy.2, sub_self]

theorem posMass_pos {x y : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (hy : y ∈ Simplex N)
    (hxy : x ≠ y) : 0 < posMass x y := by
  refine lt_of_le_of_ne (sum_nonneg fun v _ => le_max_right _ _) fun h => hxy ?_
  have h1 := (sum_eq_zero_iff_of_nonneg fun v _ => le_max_right _ _).1 h.symm
  have h2 := (sum_eq_zero_iff_of_nonneg fun v _ => le_max_right _ _).1
    ((posMass_comm hx hy).symm.trans h.symm)
  funext v
  have h1 := max_eq_right_iff.1 (h1 v (mem_univ v))
  have h2 := max_eq_right_iff.1 (h2 v (mem_univ v))
  linarith

/-- The pair of points with disjoint supports `((x - y)⁺ / c, (y - x)⁺ / c)`. -/
def deletedPair (x y : Fin (N + 1) → ℝ) : Fin 2 → Fin (N + 1) → ℝ :=
  ![fun v => max (x v - y v) 0 / posMass x y, fun v => max (y v - x v) 0 / posMass y x]

theorem deletedPair_swap (x y : Fin (N + 1) → ℝ) :
    deletedPair y x = tupAct (Equiv.swap 0 1) (deletedPair x y) := by
  funext i
  fin_cases i <;> simp [deletedPair, tupAct]

theorem mem_simplex_normalizedPart {x y : Fin (N + 1) → ℝ} (h : 0 < posMass x y) :
    (fun v => max (x v - y v) 0 / posMass x y) ∈ Simplex N :=
  ⟨fun v => div_nonneg (le_max_right _ _) h.le, by
    rw [← sum_div]
    exact div_self h.ne'⟩

theorem supp_normalizedPart_subset {x y : Fin (N + 1) → ℝ} (hy : y ∈ Simplex N) :
    supp (fun v => max (x v - y v) 0 / posMass x y) ⊆ supp x := by
  intro v hv
  rw [mem_supp] at hv ⊢
  intro h0
  refine hv ?_
  rw [max_eq_right (by linarith [hy.1 v]), zero_div]

/-- The pair `deletedPair x y` lies in the deleted product. -/
theorem deletedPair_mem (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) {x y : Fin (N + 1) → ℝ}
    (hx : x ∈ K.space) (hy : y ∈ K.space) (hxy : x ≠ y) :
    deletedPair x y ∈ PiK K ![n, n] := by
  have hx' : x ∈ Simplex N := ⟨hx.1, hx.2.1⟩
  have hy' : y ∈ Simplex N := ⟨hy.1, hy.2.1⟩
  have h1 := mem_simplex_normalizedPart (posMass_pos hx' hy' hxy)
  have h2 := mem_simplex_normalizedPart (posMass_pos hy' hx' hxy.symm)
  have f1 := K.down_closed _ hx.2.2 _ (supp_normalizedPart_subset hy')
    (supp_nonempty_of_mem_Simplex h1)
  have f2 := K.down_closed _ hy.2.2 _ (supp_normalizedPart_subset hx')
    (supp_nonempty_of_mem_Simplex h2)
  have hdisj : Disjoint (supp fun v => max (x v - y v) 0 / posMass x y)
      (supp fun v => max (y v - x v) 0 / posMass y x) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [mem_supp] at hv hv'
    rcases le_total (x v) (y v) with h | h
    · exact hv (by rw [max_eq_right (sub_nonpos.2 h), zero_div])
    · exact hv' (by rw [max_eq_right (sub_nonpos.2 h), zero_div])
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, 1, fun i => ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact h1
    · exact h2
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  · fin_cases i
    · exact hK _ f1
    · exact hK _ f2
  · fin_cases i
    · exact f1
    · exact f2

theorem continuous_deletedPair :
    Continuous fun z : Conf₂ K.space => deletedPair (z.1.1 : Fin (N + 1) → ℝ) z.1.2 := by
  have hS : ∀ x : K.space, (x : Fin (N + 1) → ℝ) ∈ Simplex N := fun x => ⟨x.2.1, x.2.2.1⟩
  have hc1 : Continuous fun z : Conf₂ K.space => (z.1.1 : Fin (N + 1) → ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hc2 : Continuous fun z : Conf₂ K.space => (z.1.2 : Fin (N + 1) → ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have key : ∀ {a b : Conf₂ K.space → Fin (N + 1) → ℝ}, Continuous a → Continuous b →
      (∀ z, 0 < posMass (a z) (b z)) →
      Continuous fun z => (fun v => max (a z v - b z v) 0 / posMass (a z) (b z)) := by
    intro a b ha hb hpos
    have hv : ∀ v, Continuous fun z => max (a z v - b z v) 0 := fun v =>
      (((continuous_apply v).comp ha).sub ((continuous_apply v).comp hb)).max continuous_const
    exact continuous_pi fun v =>
      (hv v).div (continuous_finsetSum _ fun w _ => hv w) fun z => (hpos z).ne'
  have hne : ∀ z : Conf₂ K.space, (z.1.1 : Fin (N + 1) → ℝ) ≠ z.1.2 := fun z h =>
    z.2 (Subtype.ext h)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact key hc1 hc2 fun z => posMass_pos (hS _) (hS _) (hne z)
  · exact key hc2 hc1 fun z => posMass_pos (hS _) (hS _) (hne z).symm

/-- **Odd maps on the configuration space of two points and on the simplicial deleted product.** For
a complex `K` of dimension at most `n` there is a continuous map `Conf₂ |K| → S^{d-1}` that is odd
for the exchange of the points if and only if there is an `𝔖₂`-map from the simplicial deleted
product `Π_2^{(n,n)}(K)` to `S(W_2^{⊕d}) ≅ S^{d-1}`. -/
theorem oddSphereMap_iff_exists_srMap (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) :
    HW.OddSphereMap K.space d ↔
      ∃ g, IsSrMap tupAct tupAct (PiK K ![n, n]) (SW 2 d) g := by
  refine ⟨HW.exists_srMap_PiK_of_oddSphereMap ![n, n], ?_⟩
  rintro ⟨g, hg⟩
  let P : Conf₂ K.space → Fin 2 → Fin (N + 1) → ℝ := fun z => deletedPair z.1.1 z.1.2
  have hP : ∀ z, P z ∈ PiK K ![n, n] := fun z =>
    deletedPair_mem hK z.1.1.2 z.1.2.2 fun h => z.2 (Subtype.ext h)
  have hgP : Continuous fun z => g (P z) := hg.1.comp_continuous continuous_deletedPair hP
  -- the first component of a point of `S(W_2^{⊕d})` is nonzero, and the second is its negative
  have hneg : ∀ z, g (P z) 1 = -g (P z) 0 := fun z => by
    have h : ∑ i, g (P z) i = 0 := (hg.2.1 (hP z)).1
    rw [Fin.sum_univ_two] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  have hne : ∀ z, g (P z) 0 ≠ 0 := fun z h => by
    have h1 := (hg.2.1 (hP z)).2
    rw [Fin.sum_univ_two, hneg z, h] at h1
    simp at h1
  let u : Conf₂ K.space → EuclideanSpace ℝ (Fin d) := fun z => WithLp.toLp 2 (g (P z) 0)
  have hu : Continuous u :=
    (PiLp.continuous_toLp 2 _).comp ((continuous_apply 0).comp hgP)
  have hune : ∀ z, ‖u z‖ ≠ 0 := fun z h => hne z <| by
    have := norm_eq_zero.1 h
    exact congrArg (WithLp.ofLp (p := 2)) this
  have hodd : ∀ z, u (Conf₂.swap z) = -u z := fun z => by
    have h : P (Conf₂.swap z) = tupAct (Equiv.swap 0 1) (P z) := deletedPair_swap _ _
    change WithLp.toLp 2 (g (P (Conf₂.swap z)) 0) = -WithLp.toLp 2 (g (P z) 0)
    rw [h, hg.2.2 _ _ (hP z), ← WithLp.toLp_neg, ← hneg z]
    simp [tupAct]
  refine ⟨⟨fun z => ⟨‖u z‖⁻¹ • u z, ?_⟩, ?_⟩, fun z => Subtype.ext ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hune z)]
  · exact ((hu.norm.inv₀ hune).smul hu).subtype_mk _
  · change ‖u (Conf₂.swap z)‖⁻¹ • u (Conf₂.swap z) = -(‖u z‖⁻¹ • u z)
    rw [hodd, norm_neg, smul_neg]

end TopComb.VanKampen

end
