module

public import TopComb.Hom.BoxComplexHomotopy
public import TopComb.KneserProducts.Graphs

/-!
# The box complex of a categorical product

For finite graphs `G` and `H` the box complex of the categorical product `G × H` is
`ℤ/2`-homotopy equivalent to the product of the box complexes with the diagonal action
(`nonempty_equivariantHomotopyEquiv_boxComplex_tensor`). More generally the space `Hom(r, s × s')`
is equivariantly homotopy equivalent to `Hom(r, s) × Hom(r, s')` for all relations `r`, `s`, `s'`
and every involution of `r` (`homInvProdEquiv`). The points of these spaces are families of
probability vectors. One map takes the marginals and the other one takes the products of
probability vectors, and the homotopy is linear.

* `equivariantHomotopic_of_joined`: equivariant homotopies along segments in `Hom(r, s)`;
* `prodEquiv`: the product of two equivariant homotopy equivalences;
* `ind_boxComplex_tensor`: `ind B(G × H) = ind (B(G) × B(H))`.

## References

* M. Wrochna, *On inverse powers of graphs and topological implications of Hedetniemi's conjecture*,
  J. Combin. Theory Ser. B 139 (2019), arXiv:1712.03196, Lemma 2.1.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex

namespace TopComb.GraphPowers

open HomComplex Lovasz

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

/-! ### Products of equivariant homotopy equivalences -/

section Prod

variable {G X X' Y Y' : Type*} [Monoid G] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] [MulAction G X] [MulAction G X'] [MulAction G Y]
  [MulAction G Y']

/-- The product of two equivariant maps, for the diagonal actions. -/
def prodMapEquivariant (f : EquivariantMap G X X') (g : EquivariantMap G Y Y') :
    EquivariantMap G (X × Y) (X' × Y') where
  toFun p := (f p.1, g p.2)
  continuous_toFun := (f.continuous.comp continuous_fst).prodMk (g.continuous.comp continuous_snd)
  map_smul' a p := Prod.ext (f.map_smul a p.1) (g.map_smul a p.2)

/-- Products of homotopic equivariant maps are homotopic. -/
theorem prodMapEquivariant_homotopic {f f' : EquivariantMap G X X'} {g g' : EquivariantMap G Y Y'}
    (hf : EquivariantHomotopic f f') (hg : EquivariantHomotopic g g') :
    EquivariantHomotopic (prodMapEquivariant f g) (prodMapEquivariant f' g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨K⟩ := hg
  refine ⟨⟨⟨⟨fun z => (F (z.1, z.2.1), K (z.1, z.2.2)), ?_⟩, fun p => ?_, fun p => ?_⟩,
    fun t a p => ?_⟩⟩
  · exact (F.continuous.comp (by fun_prop)).prodMk (K.continuous.comp (by fun_prop))
  · exact Prod.ext (F.apply_zero p.1) (K.apply_zero p.2)
  · exact Prod.ext (F.apply_one p.1) (K.apply_one p.2)
  · exact Prod.ext (F.map_smul t a p.1) (K.map_smul t a p.2)

/-- The product of two equivariant homotopy equivalences, for the diagonal actions. -/
def prodEquiv (e : EquivariantHomotopyEquiv G X X') (e' : EquivariantHomotopyEquiv G Y Y') :
    EquivariantHomotopyEquiv G (X × Y) (X' × Y') where
  toFun := prodMapEquivariant e.toFun e'.toFun
  invFun := prodMapEquivariant e.invFun e'.invFun
  left_inv := prodMapEquivariant_homotopic e.left_inv e'.left_inv
  right_inv := prodMapEquivariant_homotopic e.right_inv e'.right_inv

end Prod

/-! ### Homotopies along segments -/

section Segment

variable {V W W' : Type} [Fintype W] [Fintype W'] {r : V → V → Prop} {s : W → W → Prop}
  {s' : W' → W' → Prop} {γ : RelInvolution r}

/-- **Equivariant homotopies along segments.** Let `f` and `g` be equivariant maps to `Hom(r, s)`.
If for every point `x` and all related `a`, `b` the union of the supports of `f(x)_a` and `g(x)_a`
is completely joined to the union of the supports of `f(x)_b` and `g(x)_b`, then `f` and `g` are
equivariantly homotopic. -/
theorem equivariantHomotopic_of_joined {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    (f g : EquivariantMap ℤˣ X (HomInv γ s))
    (h : ∀ x a b, r a b → ∀ u w, ((f x).pt a u ≠ 0 ∨ (g x).pt a u ≠ 0) →
      ((f x).pt b w ≠ 0 ∨ (g x).pt b w ≠ 0) → s u w) : EquivariantHomotopic f g := by
  have hsupp (t : unitInterval) (x : X) (v : V) (w : W)
      (hw : (1 - (t : ℝ)) * (f x).pt v w + t * (g x).pt v w ≠ 0) :
      (f x).pt v w ≠ 0 ∨ (g x).pt v w ≠ 0 := by
    by_contra! hc
    exact hw (by simp [hc.1, hc.2])
  have hsum (x : HomInv γ s) (v : V) : ∑ w, x.pt v w = 1 := HomSp.sum_pt (HomInv.toHomSp γ x) v
  have hnn (x : HomInv γ s) (v : V) (w : W) : 0 ≤ x.pt v w := HomSp.pt_nonneg _ v w
  let H (z : unitInterval × X) : HomInv γ s :=
    HomSp.mk (fun v w => (1 - (z.1 : ℝ)) * (f z.2).pt v w + z.1 * (g z.2).pt v w)
      ⟨fun v w => add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.2.2) (hnn _ _ _))
          (mul_nonneg z.1.2.1 (hnn _ _ _)), fun v => by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, hsum]
        ring, fun a b hab u w hu hw => h _ _ _ hab _ _ (hsupp _ _ _ _ hu) (hsupp _ _ _ _ hw)⟩
  have hH (z : unitInterval × X) (v : V) (w : W) :
      (H z).pt v w = (1 - (z.1 : ℝ)) * (f z.2).pt v w + z.1 * (g z.2).pt v w := rfl
  have hcont : Continuous H := by
    refine HomSp.continuous_of_continuous_pt (continuous_pi fun v => continuous_pi fun w => ?_)
    have hpt (k : EquivariantMap ℤˣ X (HomInv γ s)) :
        Continuous fun z : unitInterval × X => (k z.2).pt v w :=
      (continuous_apply w).comp ((continuous_apply v).comp ((HomInv.continuous_pt γ).comp
        (k.continuous.comp continuous_snd)))
    have ht : Continuous fun z : unitInterval × X => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul (hpt f)).add (ht.mul (hpt g))
  refine ⟨⟨⟨⟨H, hcont⟩, fun x => ?_, fun x => ?_⟩, fun t a x => ?_⟩⟩
  · exact HomInv.ext (by funext v w; exact (hH _ v w).trans (by simp))
  · exact HomInv.ext (by funext v w; exact (hH _ v w).trans (by simp))
  · change H (t, a • x) = a • H (t, x)
    rcases Int.units_eq_one_or a with rfl | rfl
    · rw [one_smul, one_smul]
    · refine HomInv.ext ?_
      funext v w
      rw [HomInv.pt_neg_one_smul, hH, hH]
      simp only [EquivariantMap.map_smul, HomInv.pt_neg_one_smul]

/-! ### The space of maps to a product -/

/-- The products of the probability vectors of two points. -/
def prodPt : EquivariantMap ℤˣ (HomInv γ s × HomInv γ s') (HomInv γ (prodRel s s')) :=
  HomInv.equivariantMap (Y := HomInv γ (prodRel s s'))
    ⟨fun p => HomSp.mk (fun v w => p.1.pt v w.1 * p.2.pt v w.2)
      ⟨fun v w => mul_nonneg (HomSp.pt_nonneg _ v _) (HomSp.pt_nonneg _ v _), fun v => by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum]
        exact (sum_congr rfl fun w _ => by
          rw [show ∑ w', p.2.pt v w' = 1 from HomSp.sum_pt _ v, mul_one]; rfl).trans
          (HomSp.sum_pt (HomInv.toHomSp γ p.1) v),
        fun a b hab u w hu hw => ⟨HomSp.rel (HomInv.toHomSp γ p.1) hab (left_ne_zero_of_mul hu)
          (left_ne_zero_of_mul hw), HomSp.rel (HomInv.toHomSp γ p.2) hab
          (right_ne_zero_of_mul hu) (right_ne_zero_of_mul hw)⟩⟩, by
      refine HomSp.continuous_of_continuous_pt (continuous_pi fun v => continuous_pi fun w => ?_)
      exact ((continuous_apply w.1).comp ((continuous_apply v).comp
          ((HomInv.continuous_pt γ).comp continuous_fst))).mul
        ((continuous_apply w.2).comp ((continuous_apply v).comp
          ((HomInv.continuous_pt γ).comp continuous_snd)))⟩ fun p => HomInv.ext <| by
    funext v w
    rw [HomInv.pt_neg_one_smul]
    change (((-1 : ℤˣ) • p.1).pt v w.1) * (((-1 : ℤˣ) • p.2).pt v w.2) = _
    rw [HomInv.pt_neg_one_smul, HomInv.pt_neg_one_smul]
    rfl

theorem prodPt_pt (p : HomInv γ s × HomInv γ s') (v : V) (w : W × W') :
    (prodPt p).pt v w = p.1.pt v w.1 * p.2.pt v w.2 := rfl

/-- The projections of a product of relations. -/
def prodRelFst (s : W → W → Prop) (s' : W' → W' → Prop) : prodRel s s' →r s := ⟨Prod.fst, And.left⟩

/-- The projections of a product of relations. -/
def prodRelSnd (s : W → W → Prop) (s' : W' → W' → Prop) : prodRel s s' →r s' :=
  ⟨Prod.snd, And.right⟩

variable [DecidableEq W] [DecidableEq W']

/-- The marginals of the probability vectors of a point. -/
def marginals : EquivariantMap ℤˣ (HomInv γ (prodRel s s')) (HomInv γ s × HomInv γ s') where
  toFun x := (HomInv.mapEquivariant (prodRelFst s s') x, HomInv.mapEquivariant (prodRelSnd s s') x)
  continuous_toFun := (EquivariantMap.continuous _).prodMk (EquivariantMap.continuous _)
  map_smul' a x := Prod.ext (EquivariantMap.map_smul _ a x) (EquivariantMap.map_smul _ a x)

theorem marginals_fst_pt (x : HomInv γ (prodRel s s')) (v : V) (w : W) :
    (marginals x).1.pt v w = ∑ u ∈ univ.filter (fun u : W × W' => u.1 = w), x.pt v u := rfl

theorem marginals_snd_pt (x : HomInv γ (prodRel s s')) (v : V) (w : W') :
    (marginals x).2.pt v w = ∑ u ∈ univ.filter (fun u : W × W' => u.2 = w), x.pt v u := rfl

variable (γ s s') in
/-- **`Hom(r, s × s') ≃ Hom(r, s) × Hom(r, s')`**, equivariantly for every involution of `r`. -/
def homInvProdEquiv : EquivariantHomotopyEquiv ℤˣ (HomInv γ (prodRel s s'))
    (HomInv γ s × HomInv γ s') where
  toFun := marginals
  invFun := prodPt
  left_inv := by
    refine equivariantHomotopic_of_joined _ _ fun x a b hab u w hu hw => ?_
    have key (v : V) (u : W × W') (h : (prodPt (marginals x)).pt v u ≠ 0 ∨ x.pt v u ≠ 0) :
        (∃ u₁, x.pt v u₁ ≠ 0 ∧ u₁.1 = u.1) ∧ ∃ u₂, x.pt v u₂ ≠ 0 ∧ u₂.2 = u.2 := by
      rcases h with h | h
      · rw [prodPt_pt, marginals_fst_pt, marginals_snd_pt] at h
        obtain ⟨u₁, h₁, h₁'⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h)
        obtain ⟨u₂, h₂, h₂'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        exact ⟨⟨u₁, h₁', (mem_filter.mp h₁).2⟩, u₂, h₂', (mem_filter.mp h₂).2⟩
      · exact ⟨⟨u, h, rfl⟩, u, h, rfl⟩
    obtain ⟨⟨u₁, hu₁, h₁⟩, u₂, hu₂, h₂⟩ := key a u hu
    obtain ⟨⟨w₁, hw₁, h₃⟩, w₂, hw₂, h₄⟩ := key b w hw
    refine ⟨h₁ ▸ h₃ ▸ ?_, h₂ ▸ h₄ ▸ ?_⟩
    · exact (HomSp.rel (HomInv.toHomSp γ x) hab hu₁ hw₁).1
    · exact (HomSp.rel (HomInv.toHomSp γ x) hab hu₂ hw₂).2
  right_inv := by
    have h : (marginals.comp prodPt : EquivariantMap ℤˣ (HomInv γ s × HomInv γ s') _) =
        EquivariantMap.id _ _ := by
      refine DFunLike.ext _ _ fun p => Prod.ext (HomInv.ext ?_) (HomInv.ext ?_)
      · funext v w
        change (marginals (prodPt p)).1.pt v w = p.1.pt v w
        rw [marginals_fst_pt, show (univ.filter fun u : W × W' => u.1 = w) = {w} ×ˢ univ by
          ext ⟨a, b⟩; simp [eq_comm], sum_product, sum_singleton]
        simp only [prodPt_pt, ← mul_sum]
        rw [show ∑ w', p.2.pt v w' = 1 from HomSp.sum_pt _ v, mul_one]
      · funext v w
        change (marginals (prodPt p)).2.pt v w = p.2.pt v w
        rw [marginals_snd_pt, show (univ.filter fun u : W × W' => u.2 = w) = univ ×ˢ {w} by
          ext ⟨a, b⟩; simp [eq_comm], sum_product]
        simp only [prodPt_pt, sum_singleton, ← sum_mul]
        rw [show ∑ w', p.1.pt v w' = 1 from HomSp.sum_pt _ v, one_mul]
    rw [h]
    exact EquivariantHomotopic.refl _

end Segment

/-! ### Box complexes -/

section BoxComplex

variable {V W : Type}

/-- The box complex `B(G)` of a finite graph is `ℤ/2`-homotopy equivalent to `Hom(K₂, G)`, the space
of the pairs of probability vectors with completely joined supports. -/
theorem nonempty_equivariantHomotopyEquiv_homInv_boxComplex [Fintype V] (G : SimpleGraph V) :
    Nonempty (EquivariantHomotopyEquiv ℤˣ (HomInv (swapInvolution 0) G.Adj)
      (boxComplex G).Realization) := by
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_homInv_bip (G := G)
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_bip_boxComplex G
  exact ⟨e₁.trans e₂⟩

/-- **The box complex of the categorical product `G × H` is `ℤ/2`-homotopy equivalent to
`B(G) × B(H)`** with the diagonal action, for finite graphs `G` and `H`. This is Lemma 2.1 of
M. Wrochna, *On inverse powers of graphs and topological implications of Hedetniemi's conjecture*,
arXiv:1712.03196. -/
theorem nonempty_equivariantHomotopyEquiv_boxComplex_tensor [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (EquivariantHomotopyEquiv ℤˣ (boxComplex (KneserProducts.tensor G H)).Realization
      ((boxComplex G).Realization × (boxComplex H).Realization)) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_homInv_boxComplex (KneserProducts.tensor G H)
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_homInv_boxComplex G
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_homInv_boxComplex H
  exact ⟨(e.symm.trans (homInvProdEquiv G.Adj H.Adj (swapInvolution 0))).trans (prodEquiv e₁ e₂)⟩

/-- `ind B(G × H) = ind (B(G) × B(H))` for finite graphs `G` and `H`. -/
theorem ind_boxComplex_tensor [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Z2.ind (boxComplex (KneserProducts.tensor G H)).Realization =
      Z2.ind ((boxComplex G).Realization × (boxComplex H).Realization) := by
  obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_boxComplex_tensor G H
  exact le_antisymm (Z2.ind_le_of_equivariantMap e.toFun) (Z2.ind_le_of_equivariantMap e.invFun)

end BoxComplex

end TopComb.GraphPowers
