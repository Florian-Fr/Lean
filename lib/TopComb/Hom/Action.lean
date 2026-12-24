module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Topology.Homeomorph.Defs
public import TopComb.Hom.Bridge

/-!
# Hom complexes: functoriality, cellular maps and actions of automorphism groups

For relations `r` on `V` and `s` on `W`, homomorphisms `f : r → r'` and `g : s → s'` induce maps
`HomSp.comap f : Hom(r', s) → Hom(r, s)` and `HomSp.map g : Hom(r, s) → Hom(r, s')` of spaces and
`HomCell.comap f`, `HomCell.map g` of the posets of cells. They correspond to each other under the
homeomorphism of `TopComb.Hom.Bridge`.

* `HomSp.map_id`, `HomSp.map_comp`, `HomSp.comap_id`, `HomSp.comap_comp`, `HomSp.map_comap`: the
  functor laws, and the exchange law.
* `HomSp.image_map_closedCell`: the map `HomSp.map g` sends the closed cell of `η` onto the closed
  cell of the image of `η`. For injective `f`, `HomSp.comap f` sends the closed cell of `η` onto
  that of `η ∘ f` (`HomSp.image_comap_closedCell`).
* `HomSp.IsPolyhedral`, `HomSp.IsCellular`: maps that send cells onto cells and are linear on
  cells; maps that preserve the skeleta. The maps `HomSp.map g` have both properties, and so has
  `HomSp.comap f` for injective `f`.
* `HomCell.congr_mul`, `HomSp.congr`: the action of `Aut(r) × Aut(s)` on the poset of cells and on
  the space, `((a, b) • x)_v (w) = x_{a⁻¹ v} (b⁻¹ w)`, with the homomorphisms `HomCell.autLeft`,
  `HomCell.autRight`, `HomSp.autLeft`, `HomSp.autRight` from the two factors;
  `HomSp.ofRealization_smul`: the homeomorphism of `TopComb.Hom.Bridge` is equivariant.
* `HomCell.comap_ne_self`, `HomSp.comap_ne_self`: if `s` has no loops and `γ` moves some `v` along
  an edge, the induced map has no fixed points.
* `HomInvCells γ s`: the order complex of the cells with the involution induced by an involution
  `γ` of `r`; `HomInvCells.toHomInv`, `HomInvCells.ofHomInv` are inverse equivariant
  homeomorphisms between it and `HomInv γ s`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 18.3, pp. 315–319.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb

open ProductComplex

/-! ### Cells -/

namespace HomCell

variable {V V' W W' : Type*} {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop}
  {s' : W' → W' → Prop}

/-- Restriction along an injective homomorphism of the first argument does not raise the dimension
of cells. -/
theorem dim_comap_le [Fintype V] [Fintype V'] {f : r →r r'} (hf : Function.Injective f)
    (η : HomCell r' s) : dim (comap f η).1 ≤ dim η.1 := by
  classical
  unfold dim
  calc ∑ v, (#((comap f η).1 v).1 - 1) = ∑ v ∈ univ.image f, (#(η.1 v).1 - 1) :=
        (sum_image (f := fun v' => #(η.1 v').1 - 1) fun _ _ _ _ h => hf h).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- If `s` has no loops and `v` is related to `γ v` for some `v`, then the map of cells induced by
`γ` fixes no cell. -/
theorem comap_ne_self [Std.Irrefl s] {γ : r →r r} {v : V} (hv : r v (γ v)) (η : HomCell r s) :
    comap γ η ≠ η := by
  intro h
  obtain ⟨u, hu⟩ := (η.1 v).2
  have hu' : u ∈ (η.1 (γ v)).1 := by
    rw [← comap_apply γ η v, h]
    exact hu
  exact Std.Irrefl.irrefl u (η.2 v (γ v) hv u hu u hu')

/-- If `s` has no loops and `v` is related to `γ v` for some `v`, then a cell and its image under
the map induced by `γ` are not comparable: `γ η` is not a face of `η`. -/
theorem not_comap_le [Std.Irrefl s] {γ : r →r r} {v : V} (hv : r v (γ v)) (η : HomCell r s) :
    ¬ comap γ η ≤ η ∧ ¬ η ≤ comap γ η := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (η.1 (γ v)).2
    exact Std.Irrefl.irrefl u (η.2 v (γ v) hv u (h v hu) u hu)
  · intro h
    obtain ⟨u, hu⟩ := (η.1 v).2
    exact Std.Irrefl.irrefl u (η.2 v (γ v) hv u hu u (h v hu))

/-! #### Automorphisms -/

section Aut

variable [DecidableEq W]

/-- The action of `Aut(r) × Aut(s)` on the cells of `Hom(r, s)`: `(a, b)` sends `η` to
`b ∘ η ∘ a⁻¹`. -/
instance : MulAction ((r ≃r r) × (s ≃r s)) (HomCell r s) where
  smul g η := congr g.1 g.2 η
  one_smul _ := Subtype.ext <| funext fun _ => Subtype.ext image_id
  mul_smul g h _ := Subtype.ext <| funext fun _ => Subtype.ext
    (image_image (f := h.2) (g := g.2)).symm

theorem smul_def (g : (r ≃r r) × (s ≃r s)) (η : HomCell r s) : g • η = congr g.1 g.2 η := rfl

@[simp] theorem smul_apply (g : (r ≃r r) × (s ≃r s)) (η : HomCell r s) (v : V) :
    ((g • η).1 v).1 = (η.1 (g.1.symm v)).1.image g.2 := rfl

variable (r s)

/-- `Aut(r) × Aut(s)` acts by automorphisms of the poset of cells. -/
def aut : (r ≃r r) × (s ≃r s) →* (HomCell r s ≃o HomCell r s) where
  toFun g := congr g.1 g.2
  map_one' := RelIso.ext fun η => one_smul ((r ≃r r) × (s ≃r s)) η
  map_mul' g h := RelIso.ext fun η => mul_smul g h η

/-- The action of `Aut(r)` on the cells of `Hom(r, s)`: `a` sends `η` to `η ∘ a⁻¹`. -/
def autLeft : (r ≃r r) →* (HomCell r s ≃o HomCell r s) := (aut r s).comp (MonoidHom.inl _ _)

/-- The action of `Aut(s)` on the cells of `Hom(r, s)`: `b` sends `η` to `b ∘ η`. -/
def autRight : (s ≃r s) →* (HomCell r s ≃o HomCell r s) := (aut r s).comp (MonoidHom.inr _ _)

variable {r s}

theorem autLeft_apply (a : r ≃r r) (η : HomCell r s) :
    autLeft r s a η = comap a.symm.toRelEmbedding.toRelHom η :=
  Subtype.ext <| funext fun _ => Subtype.ext image_id

theorem autRight_apply (b : s ≃r s) (η : HomCell r s) :
    autRight r s b η = map b.toRelEmbedding.toRelHom η := rfl

end Aut

end HomCell

/-! ### Points -/

namespace HomComplex

variable {V V' V'' W W' W'' : Type} [Fintype W] [Fintype W'] [Fintype W''] {r : V → V → Prop}
  {r' : V' → V' → Prop} {r'' : V'' → V'' → Prop} {s : W → W → Prop} {s' : W' → W' → Prop}
  {s'' : W'' → W'' → Prop}

/-- Pushing forward along the identity. -/
theorem HomK.push_id [DecidableEq W] (y : W → ℝ) : HomK.push id y = y := by
  funext w
  simp [HomK.push, filter_eq']

omit [Fintype W''] in
/-- Pushing forward along a composite map. -/
theorem HomK.push_comp [DecidableEq W'] [DecidableEq W''] (g : W' → W'') (f : W → W') (y : W → ℝ) :
    HomK.push (g ∘ f) y = HomK.push g (HomK.push f y) := by
  funext w
  unfold HomK.push
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun u => (g ∘ f) u = w)
    (t := univ.filter fun u' => g u' = w) (g := f)
    (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩)]
  refine sum_congr rfl fun u' hu' => sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.1 hu').2, h⟩⟩

omit [Fintype W'] in
/-- Pushing forward along a bijection. -/
theorem HomK.push_equiv [DecidableEq W'] (e : W ≃ W') (y : W → ℝ) (w : W') :
    HomK.push e y w = y (e.symm w) := by
  rw [HomK.push, show univ.filter (fun u => e u = w) = {e.symm w} by
    ext u
    simp [Equiv.eq_symm_apply], sum_singleton]

namespace HomSp

/-! #### Functor laws -/

@[simp] theorem map_id [DecidableEq W] :
    map (r := r) (RelHom.id s) = ContinuousMap.id (HomSp r s) :=
  ContinuousMap.ext fun x => ext (funext fun v => HomK.push_id (x.pt v))

/-- **Functoriality in the second argument.** -/
theorem map_comp [DecidableEq W'] [DecidableEq W''] (g : s' →r s'') (f : s →r s') :
    map (r := r) (g.comp f) = (map g).comp (map f) :=
  ContinuousMap.ext fun x => ext (funext fun v => HomK.push_comp g f (x.pt v))

@[simp] theorem comap_id : comap (s := s) (RelHom.id r) = ContinuousMap.id (HomSp r s) := rfl

/-- **Functoriality in the first argument.** -/
theorem comap_comp (g : r' →r r'') (f : r →r r') :
    comap (s := s) (g.comp f) = (comap f).comp (comap g) := rfl

/-- The maps induced in the two arguments commute. -/
theorem map_comap [DecidableEq W'] (g : s →r s') (f : r →r r') :
    (map g).comp (comap f) = (comap (s := s') f).comp (map g) := rfl

/-! #### Images of cells -/

/-- The image of the closed cell of `η` under the map induced by a homomorphism of the second
argument is the closed cell of the image of `η`. -/
theorem image_map_closedCell [DecidableEq W'] (f : s →r s') (η : HomCell r s) :
    map f '' (closedCell η.1 : Set (HomSp r s)) = closedCell (HomCell.map f η).1 := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedCell_iff, cell_map]
    exact (HomCell.map f).monotone (mem_closedCell_iff.1 hx)
  intro y hy
  -- distribute the weight of `w'` in `y` over the elements of the fibre in `η v`
  have hy' (v : V) (w' : W') (h : y.pt v w' ≠ 0) :
      ((η.1 v).1.filter fun w => f w = w').Nonempty := by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (hy v w' h)
    exact ⟨w, mem_filter.2 ⟨hw, rfl⟩⟩
  let c (v : V) (w' : W') : ℕ := #((η.1 v).1.filter fun w => f w = w')
  let x (v : V) (w : W) : ℝ := if w ∈ (η.1 v).1 then y.pt v (f w) * (c v (f w) : ℝ)⁻¹ else 0
  have hpush (v : V) (w' : W') : HomK.push f (x v) w' = y.pt v w' := by
    have h : HomK.push f (x v) w' =
        ∑ w ∈ (η.1 v).1.filter fun w => f w = w', y.pt v w' * (c v w' : ℝ)⁻¹ := by
      rw [HomK.push]
      refine (sum_subset_zero_on_sdiff (fun w hw => mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 hw).2⟩) (fun w hw => ?_) fun w hw => ?_).symm
      · rw [mem_sdiff, mem_filter, mem_filter] at hw
        exact ite_eq_right fun h => hw.2 ⟨h, hw.1.2⟩
      · obtain ⟨h₁, rfl⟩ := mem_filter.1 hw
        exact (ite_eq_left h₁).symm
    rw [h, sum_const, nsmul_eq_mul]
    by_cases h0 : y.pt v w' = 0
    · rw [h0, zero_mul, mul_zero]
    · have : (c v w' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hy' v w' h0).card_pos.ne'
      change (c v w' : ℝ) * _ = _
      field_simp
  have hx : x ∈ homRelSet r s := by
    refine mem_homRelSet_iff_exists_cell.2 ⟨fun v w => ?_, fun v => ?_, η.1, η.2, fun v w h => ?_⟩
    · change 0 ≤ ite _ _ _
      split_ifs
      · exact mul_nonneg (y.pt_nonneg _ _) (by positivity)
      · exact le_rfl
    · rw [← sum_fiberwise univ f (x v), ← y.sum_pt v]
      exact sum_congr rfl fun w' _ => hpush v w'
    · exact (ite_ne_right_iff.1 h).1
  exact ⟨mk x hx, fun v w h => (ite_ne_right_iff.1 h).1,
    ext (funext fun v => funext fun w' => hpush v w')⟩

/-- The map induced by a homomorphism of the first argument sends the closed cell of `η` into the
closed cell of `η ∘ f`. -/
theorem mapsTo_comap_closedCell (f : r →r r') (η : HomCell r' s) :
    Set.MapsTo (comap f) (closedCell η.1 : Set (HomSp r' s)) (closedCell (HomCell.comap f η).1) :=
  fun _ hx v w hw => hx (f v) w hw

/-- For an injective homomorphism of the first argument, the image of the closed cell of `η` is the
closed cell of `η ∘ f`. -/
theorem image_comap_closedCell {f : r →r r'} (hf : Function.Injective f) (η : HomCell r' s) :
    comap f '' (closedCell η.1 : Set (HomSp r' s)) = closedCell (HomCell.comap f η).1 := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 (mapsTo_comap_closedCell f η)) fun y hy => ?_
  classical
  obtain ⟨b, hb⟩ := cell_surjective η
  let x (v' : V') : W → ℝ := if h : ∃ v, f v = v' then y.pt h.choose else b.pt v'
  have hxf (v : V) : x (f v) = y.pt v := by
    have h : ∃ u, f u = f v := ⟨v, rfl⟩
    exact (dite_eq_left h).trans (congrArg y.pt (hf h.choose_spec))
  have hsupp (v' : V') (w : W) (hw : x v' w ≠ 0) : w ∈ (η.1 v').1 := by
    by_cases h : ∃ v, f v = v'
    · obtain ⟨v, rfl⟩ := h
      rw [hxf] at hw
      exact hy v w hw
    · rw [show x v' = b.pt v' from dite_eq_right h] at hw
      rw [← hb]
      exact mem_cell.2 hw
  have hx : x ∈ homRelSet r' s := by
    refine mem_homRelSet_iff_exists_cell.2 ⟨fun v' w => ?_, fun v' => ?_, η.1, η.2, hsupp⟩
    · change 0 ≤ (dite _ _ _ : W → ℝ) w
      split_ifs
      exacts [y.pt_nonneg _ _, b.pt_nonneg _ _]
    · change ∑ w, (dite _ _ _ : W → ℝ) w = 1
      split_ifs
      exacts [y.sum_pt _, b.sum_pt _]
  exact ⟨mk x hx, hsupp, ext (funext hxf)⟩

/-! #### Polyhedral and cellular maps -/

/-- A map between Hom complexes is polyhedral if it sends every closed cell onto a closed cell and
is the restriction of a linear map on every closed cell. -/
def IsPolyhedral (F : HomSp r s → HomSp r' s') : Prop :=
  ∀ η : HomCell r s, ∃ (θ : HomCell r' s') (L : (V → W → ℝ) →ₗ[ℝ] V' → W' → ℝ),
    F '' closedCell η.1 = closedCell θ.1 ∧ ∀ x ∈ (closedCell η.1 : Set _), (F x).pt = L x.pt

/-- The `n`-skeleton of `Hom(r, s)`: the points whose cell has dimension at most `n`. -/
def skeleton [Fintype V] (n : ℕ) : Set (HomSp r s) := {x | dim x.cell.1 ≤ n}

/-- The `n`-skeleton is the union of the closed cells of dimension at most `n`. -/
theorem mem_skeleton_iff [Fintype V] {n : ℕ} {x : HomSp r s} :
    x ∈ skeleton n ↔ ∃ η : HomCell r s, dim η.1 ≤ n ∧ x ∈ closedCell η.1 :=
  ⟨fun h => ⟨x.cell, h, x.mem_closedCell_cell⟩, fun ⟨_, h, hx⟩ =>
    (dim_mono (mem_closedCell_iff.1 hx)).trans h⟩

/-- The skeleta are closed. -/
theorem isClosed_skeleton [Fintype V] (n : ℕ) : IsClosed (skeleton n : Set (HomSp r s)) := by
  have h : (skeleton n : Set (HomSp r s)) =
      ⋃ η ∈ {η : HomCell r s | dim η.1 ≤ n}, closedCell η.1 := by
    ext x
    simp only [mem_skeleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [h]
  exact (Set.toFinite _).isClosed_biUnion fun η _ => isClosed_closedCell η.1

/-- A map between Hom complexes is cellular if it sends the `n`-skeleton into the `n`-skeleton for
all `n`. -/
def IsCellular [Fintype V] [Fintype V'] (F : HomSp r s → HomSp r' s') : Prop :=
  ∀ n, Set.MapsTo F (skeleton n) (skeleton n)

/-- A map is cellular if and only if it does not raise the dimensions of the cells of points. -/
theorem isCellular_iff [Fintype V] [Fintype V'] {F : HomSp r s → HomSp r' s'} :
    IsCellular F ↔ ∀ x, dim (F x).cell.1 ≤ dim x.cell.1 :=
  ⟨fun h x => h (dim x.cell.1) (Set.mem_ofPred_eq ▸ le_rfl), fun h _ x hx => (h x).trans hx⟩

/-- Pushing forward along `f`, as a linear map of families of vectors. -/
def pushLinear [DecidableEq W'] (V : Type) (f : W → W') : (V → W → ℝ) →ₗ[ℝ] V → W' → ℝ where
  toFun x v := HomK.push f (x v)
  map_add' x y := by
    funext v w
    exact sum_add_distrib
  map_smul' t x := by
    funext v w
    exact (mul_sum _ _ _).symm

/-- The map induced by a homomorphism of the second argument is polyhedral. -/
theorem isPolyhedral_map [DecidableEq W'] (f : s →r s') : IsPolyhedral (map (r := r) f) :=
  fun η => ⟨HomCell.map f η, pushLinear V f, image_map_closedCell f η, fun _ _ => rfl⟩

/-- The map induced by a homomorphism of the second argument is cellular. -/
theorem isCellular_map [Fintype V] [DecidableEq W'] (f : s →r s') :
    IsCellular (map (r := r) f) :=
  isCellular_iff.2 fun x => by
    rw [cell_map]
    exact dim_mapCell_le f _

/-- The map induced by an injective homomorphism of the first argument is polyhedral. -/
theorem isPolyhedral_comap {f : r →r r'} (hf : Function.Injective f) :
    IsPolyhedral (comap (s := s) f) :=
  fun η => ⟨HomCell.comap f η, LinearMap.funLeft ℝ (W → ℝ) f, image_comap_closedCell hf η,
    fun _ _ => rfl⟩

/-- The map induced by an injective homomorphism of the first argument is cellular. -/
theorem isCellular_comap [Fintype V] [Fintype V'] {f : r →r r'} (hf : Function.Injective f) :
    IsCellular (comap (s := s) f) :=
  isCellular_iff.2 fun x => by
    rw [cell_comap]
    exact HomCell.dim_comap_le hf _

/-! #### Isomorphisms and automorphisms -/

/-- Isomorphic relations have homeomorphic Hom complexes. -/
def congr [DecidableEq W] [DecidableEq W'] (e : r ≃r r') (e' : s ≃r s') :
    HomSp r s ≃ₜ HomSp r' s' where
  toFun := (map e'.toRelEmbedding.toRelHom).comp (comap e.symm.toRelEmbedding.toRelHom)
  invFun := (map e'.symm.toRelEmbedding.toRelHom).comp (comap e.toRelEmbedding.toRelHom)
  left_inv x := ext <| funext fun v => funext fun w => by
    refine (HomK.push_equiv e'.symm.toEquiv _ w).trans ((HomK.push_equiv e'.toEquiv _ _).trans ?_)
    change x.pt (e.symm (e v)) (e'.symm (e' w)) = _
    rw [e.symm_apply_apply, e'.symm_apply_apply]
  right_inv x := ext <| funext fun v => funext fun w => by
    refine (HomK.push_equiv e'.toEquiv _ w).trans ((HomK.push_equiv e'.symm.toEquiv _ _).trans ?_)
    change x.pt (e (e.symm v)) (e' (e'.symm w)) = _
    rw [e.apply_symm_apply, e'.apply_symm_apply]
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

@[simp] theorem pt_congr [DecidableEq W] [DecidableEq W'] (e : r ≃r r') (e' : s ≃r s')
    (x : HomSp r s) (v : V') (w : W') : (congr e e' x).pt v w = x.pt (e.symm v) (e'.symm w) :=
  HomK.push_equiv e'.toEquiv _ w

theorem cell_congr [DecidableEq W] [DecidableEq W'] (e : r ≃r r') (e' : s ≃r s')
    (x : HomSp r s) : (congr e e' x).cell = HomCell.congr e e' x.cell :=
  (cell_map _ _).trans (congrArg _ (cell_comap _ _))

/-- The homeomorphism of an order complex of cells with its space is compatible with
isomorphisms. -/
theorem ofRealization_congr [DecidableEq W] [DecidableEq W'] [DecidableEq (HomCell r' s')]
    (e : r ≃r r') (e' : s ≃r s') (z : (orderComplex (HomCell r s)).Realization) :
    ofRealization r' s' ((orderComplexMap (HomCell.congr e e' : HomCell r s →o _)).realizationMap z)
      = congr e e' (ofRealization r s z) := by
  classical
  have h : (HomCell.congr e e' : HomCell r s →o HomCell r' s') =
      (HomCell.map e'.toRelEmbedding.toRelHom).comp
        (HomCell.comap e.symm.toRelEmbedding.toRelHom) := rfl
  rw [h, orderComplexMap_comp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    ContinuousMap.comp_apply, ofRealization_map _ e'.injective, ofRealization_comap]
  rfl

section Aut

variable [DecidableEq W]

/-- The action of `Aut(r) × Aut(s)` on the space `Hom(r, s)`:
`((a, b) • x)_v (w) = x_{a⁻¹ v} (b⁻¹ w)`. -/
instance : MulAction ((r ≃r r) × (s ≃r s)) (HomSp r s) where
  smul g x := congr g.1 g.2 x
  one_smul x := ext <| funext fun v => funext fun w => pt_congr _ _ x v w
  mul_smul _ _ x := ext <| funext fun v => funext fun w =>
    (pt_congr _ _ x v w).trans ((pt_congr _ _ _ v w).trans (pt_congr _ _ x _ _)).symm

theorem smul_def (g : (r ≃r r) × (s ≃r s)) (x : HomSp r s) : g • x = congr g.1 g.2 x := rfl

@[simp] theorem pt_smul (g : (r ≃r r) × (s ≃r s)) (x : HomSp r s) (v : V) (w : W) :
    (g • x).pt v w = x.pt (g.1.symm v) (g.2.symm w) := pt_congr _ _ x v w

instance : ContinuousConstSMul ((r ≃r r) × (s ≃r s)) (HomSp r s) :=
  ⟨fun g => (congr g.1 g.2).continuous⟩

/-- The cell of `g • x` is `g • cell x`. -/
theorem cell_smul (g : (r ≃r r) × (s ≃r s)) (x : HomSp r s) : (g • x).cell = g • x.cell :=
  cell_congr _ _ x

/-- **The homeomorphism is equivariant**: the simplicial action of `Aut(r) × Aut(s)` on the order
complex of the cells corresponds to the action on the space `Hom(r, s)`. -/
theorem ofRealization_smul [DecidableEq (HomCell r s)] (g : (r ≃r r) × (s ≃r s))
    (z : (orderComplex (HomCell r s)).Realization) :
    ofRealization r s ((orderComplexMap (HomCell.aut r s g : HomCell r s →o _)).realizationMap z) =
      g • ofRealization r s z := ofRealization_congr _ _ z

variable (r s)

/-- `Aut(r) × Aut(s)` acts on the space `Hom(r, s)` by homeomorphisms. -/
def aut : (r ≃r r) × (s ≃r s) →* (HomSp r s ≃ₜ HomSp r s) where
  toFun g := congr g.1 g.2
  map_one' := Homeomorph.ext fun x => one_smul ((r ≃r r) × (s ≃r s)) x
  map_mul' g h := Homeomorph.ext fun x => mul_smul g h x

/-- The action of `Aut(r)` on the space `Hom(r, s)`: `a` acts as the map induced by `a⁻¹`. -/
def autLeft : (r ≃r r) →* (HomSp r s ≃ₜ HomSp r s) := (aut r s).comp (MonoidHom.inl _ _)

/-- The action of `Aut(s)` on the space `Hom(r, s)`: `b` acts as the map induced by `b`. -/
def autRight : (s ≃r s) →* (HomSp r s ≃ₜ HomSp r s) := (aut r s).comp (MonoidHom.inr _ _)

variable {r s}

theorem autLeft_apply (a : r ≃r r) (x : HomSp r s) :
    autLeft r s a x = comap a.symm.toRelEmbedding.toRelHom x :=
  ext (funext fun v => HomK.push_id (x.pt (a.symm v)))

theorem autRight_apply (b : s ≃r s) (x : HomSp r s) :
    autRight r s b x = map b.toRelEmbedding.toRelHom x := rfl

/-- The automorphisms of `r` and `s` act on `Hom(r, s)` by polyhedral maps. -/
theorem isPolyhedral_smul (g : (r ≃r r) × (s ≃r s)) :
    IsPolyhedral fun x : HomSp r s => g • x := by
  intro η
  refine ⟨g • η, (pushLinear V g.2).comp (LinearMap.funLeft ℝ (W → ℝ) g.1.symm), ?_, fun _ _ => rfl⟩
  refine Eq.trans ?_ ((congrArg (map _ '' ·) (image_comap_closedCell g.1.symm.injective η)).trans
    (image_map_closedCell g.2.toRelEmbedding.toRelHom _))
  exact Set.image_comp (map g.2.toRelEmbedding.toRelHom) (comap g.1.symm.toRelEmbedding.toRelHom) _

/-- The automorphisms of `r` and `s` act on `Hom(r, s)` by cellular maps. -/
theorem isCellular_smul [Fintype V] (g : (r ≃r r) × (s ≃r s)) :
    IsCellular fun x : HomSp r s => g • x :=
  fun n => (isCellular_map _ n).comp (isCellular_comap g.1.symm.injective n)

end Aut

/-- **Maps without fixed points.** If `s` has no loops and `v` is related to `γ v` for some `v`,
then the map of `Hom(r, s)` induced by the homomorphism `γ : r → r` has no fixed point. -/
theorem comap_ne_self [Std.Irrefl s] {γ : r →r r} {v : V} (hv : r v (γ v)) (x : HomSp r s) :
    comap γ x ≠ x := fun h =>
  HomCell.comap_ne_self hv x.cell ((cell_comap γ x).symm.trans (congrArg cell h))

end HomSp

/-! ### Involutions of the first relation -/

variable (γ : RelInvolution r)

/-- The realization of the order complex of the cells of `Hom(r, s)`, with the action of `ℤ/2`
given by the simplicial involution `η ↦ η ∘ γ`. -/
def HomInvCells (_γ : RelInvolution r) (s : W → W → Prop) : Type :=
  (orderComplex (HomCell r s)).Realization

namespace HomInvCells

instance : TopologicalSpace (HomInvCells γ s) :=
  inferInstanceAs (TopologicalSpace (orderComplex (HomCell r s)).Realization)

instance : T2Space (HomInvCells γ s) :=
  inferInstanceAs (T2Space (orderComplex (HomCell r s)).Realization)

/-- The realization without its action. -/
def toRealization : HomInvCells γ s ≃ₜ (orderComplex (HomCell r s)).Realization :=
  Homeomorph.refl _

open scoped Classical in
/-- The simplicial involution induced by `γ`. -/
def flip (z : HomInvCells γ s) : HomInvCells γ s :=
  (orderComplexMap (HomCell.comap (s := s) γ.toRelHom)).realizationMap (toRealization γ z)

omit [Fintype W] in
theorem flip_involutive : Function.Involutive (flip (s := s) γ) := by
  classical
  intro z
  refine Subtype.ext ?_
  change ((orderComplexMap _).realizationMap ((orderComplexMap _).realizationMap
    (toRealization γ z))).1 = _
  rw [realizationMap_orderComplexMap_val, realizationMap_orderComplexMap_val,
    ← Finsupp.mapDomain_comp]
  refine Eq.trans ?_ Finsupp.mapDomain_id
  congr 1
  exact funext fun η => Subtype.ext <| funext fun v => congrArg η.1 (γ.apply_apply v)

omit [Fintype W] in
theorem continuous_flip : Continuous (flip (s := s) γ) := by
  classical
  exact (orderComplexMap (HomCell.comap (s := s) γ.toRelHom)).realizationMap.continuous

instance : MulAction ℤˣ (HomInvCells γ s) := Z2.ofInvolution (flip γ) (flip_involutive γ)

instance : ContinuousConstSMul ℤˣ (HomInvCells γ s) :=
  Z2.continuousConstSMul_ofInvolution (flip_involutive γ) (continuous_flip γ)

variable {γ}

omit [Fintype W] in
theorem neg_one_smul (z : HomInvCells γ s) : (-1 : ℤˣ) • z = flip γ z :=
  Z2.ofInvolution_neg_one_smul (flip_involutive γ) z

theorem ofRealization_flip (z : HomInvCells γ s) :
    HomSp.ofRealization r s (toRealization γ (flip γ z)) =
      HomSp.comap γ.toRelHom (HomSp.ofRealization r s (toRealization γ z)) := by
  classical
  exact HomSp.ofRealization_comap γ.toRelHom _

/-- The homeomorphism from the order complex of the cells to the space `Hom(r, s)`, as an
equivariant map for the actions induced by an involution `γ` of `r`. -/
def toHomInv (γ : RelInvolution r) (s : W → W → Prop) :
    EquivariantMap ℤˣ (HomInvCells γ s) (HomInv γ s) :=
  HomInv.equivariantMap (X := HomInvCells γ s) (Y := HomInv γ s)
    (HomSp.ofRealization r s) fun z => by
      rw [neg_one_smul, HomInv.neg_one_smul]
      exact ofRealization_flip z

/-- The inverse of `HomInvCells.toHomInv`, for finite `V`. -/
def ofHomInv [Finite V] (γ : RelInvolution r) (s : W → W → Prop) :
    EquivariantMap ℤˣ (HomInv γ s) (HomInvCells γ s) :=
  HomInv.equivariantMap (X := HomInv γ s) (Y := HomInvCells γ s)
    ⟨(HomSp.realizationHomeomorph r s).symm, (HomSp.realizationHomeomorph r s).symm.continuous⟩
    fun x => by
      rw [neg_one_smul, HomInv.neg_one_smul]
      refine (HomSp.realizationHomeomorph r s).symm_apply_eq.2 ?_
      refine Eq.trans ?_ (ofRealization_flip _).symm
      exact congrArg (HomSp.comap γ.toRelHom)
        ((HomSp.realizationHomeomorph r s).apply_symm_apply x).symm

@[simp] theorem ofHomInv_toHomInv [Finite V] (z : HomInvCells γ s) :
    ofHomInv γ s (toHomInv γ s z) = z := (HomSp.realizationHomeomorph r s).symm_apply_apply z

@[simp] theorem toHomInv_ofHomInv [Finite V] (x : HomInv γ s) :
    toHomInv γ s (ofHomInv γ s x) = x := (HomSp.realizationHomeomorph r s).apply_symm_apply x

/-- If `γ` flips an edge and `s` has no loops, the simplicial action on the order complex of the
cells is free. -/
instance isCancelSMul [γ.FlipsEdge] [Std.Irrefl s] : IsCancelSMul ℤˣ (HomInvCells γ s) :=
  Z2.isCancelSMul_of_ne fun z h => HomInv.neg_one_smul_ne (toHomInv γ s z) <| by
    rw [← (toHomInv γ s).map_smul, h]

end HomInvCells

end HomComplex

end TopComb
