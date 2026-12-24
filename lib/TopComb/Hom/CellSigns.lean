module

public import Mathlib.Tactic.Ring
public import TopComb.Hom.CellChains

/-!
# Signs of maps of products of simplices

Maps of the vertices and permutations of the factors change the standard orientation of a product of
simplices. The signs are given by numbers of inversions.

* `inversions f s c`: the sum of the weights `c x y` over the pairs `x < y` in `s` with
  `f y < f x`; for the weight `1` the number of inversions of `f` on `s`.
* `ProductComplex.mapSign f η`: the sign `(-1)^m`, where `m` is the number of the inversions of `f`
  on the factors of `η`.
* `ProductComplex.comapSign g η`: the sign `(-1)^m`, where `m` is the sum of the products
  `dim (η (g u)) * dim (η (g v))` over the pairs `u < v` with `g v < g u`.
* `ProductComplex.facetSign_mul_mapSign`, `ProductComplex.facetSign_mul_comapSign`: the behaviour
  under the passage to a facet.
* `ProductComplex.mapSign_comp`, `ProductComplex.comapSign_comp`: composition.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.1, p. 369.
-/

@[expose] public section

open Finset

namespace TopComb

section Inversions

variable {ι κ μ : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]

/-- The sum of the weights `c x y` over the inversions of `f` on `s`, the pairs `x < y` of
elements of `s` with `f y < f x`. -/
def inversions (f : ι → κ) (s : Finset ι) (c : ι → ι → ℕ) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, if x < y ∧ f y < f x then c x y else 0

/-- The inversions with one element `w` in both orders. -/
theorem inversions_eq_erase {f : ι → κ} {s : Finset ι} {c : ι → ι → ℕ} (hc : ∀ a b, c a b = c b a)
    {w : ι} (hw : w ∈ s) :
    inversions f s c = inversions f (s.erase w) c +
      ∑ x ∈ s, if x < w ∧ f w < f x ∨ w < x ∧ f x < f w then c w x else 0 := by
  have h₁ : ∀ F : ι → ℕ, ∑ x ∈ s, F x = F w + ∑ x ∈ s.erase w, F x := fun F =>
    (add_sum_erase s F hw).symm
  unfold inversions
  rw [h₁, h₁, h₁ fun x => if x < w ∧ f w < f x ∨ w < x ∧ f x < f w then c w x else 0,
    sum_congr rfl fun x _ => h₁ _, sum_add_distrib]
  simp only [lt_irrefl, false_and, ite_false, or_self, zero_add]
  have h₂ : ∑ x ∈ s.erase w, (if x < w ∧ f w < f x ∨ w < x ∧ f x < f w then c w x else 0) =
      ∑ x ∈ s.erase w, (if w < x ∧ f x < f w then c w x else 0) +
        ∑ x ∈ s.erase w, if x < w ∧ f w < f x then c x w else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy x w with h | rfl | h
    · simp [h, h.not_gt, hc x w]
    · simp
    · simp [h, h.not_gt]
  rw [h₂]
  ring

/-- Counting the elements before `w` and before `f w`, with weights. -/
theorem sum_inversion_add (f : ι → κ) (s : Finset ι) (m : ι → ℕ) (w : ι) :
    (∑ x ∈ s, if x < w ∧ f w < f x ∨ w < x ∧ f x < f w then m x else 0) +
        ∑ x ∈ s with f x < f w, m x + ∑ x ∈ s with x < w ∧ f x = f w, m x =
      ∑ x ∈ s with x < w, m x + 2 * ∑ x ∈ s with w < x ∧ f x < f w, m x := by
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy x w with h | rfl | h
  · rcases lt_trichotomy (f x) (f w) with h' | h' | h'
    · simp [h, h', h.not_gt, h'.not_gt, h'.ne]
    · simp [h, h', h.not_gt]
    · simp [h, h', h.not_gt, h'.not_gt, h'.ne']
  · simp
  · rcases lt_trichotomy (f x) (f w) with h' | h' | h'
    · simp [h, h', h.not_gt, two_mul]
    · simp [h', h.not_gt]
    · simp [h, h', h.not_gt, h'.not_gt]

/-- **Inversions of a composition**: modulo `2`, the inversions of `g ∘ f` are the inversions of `f`
and those of `g`. -/
theorem even_inversions_comp {f : ι → κ} {g : κ → μ} {s : Finset ι}
    (hgf : Set.InjOn (g ∘ f) s) {c : ι → ι → ℕ} (hc : ∀ a b, c a b = c b a) {c' : κ → κ → ℕ}
    (hc' : ∀ x ∈ s, ∀ y ∈ s, c' (f x) (f y) = c x y) :
    Even (inversions (g ∘ f) s c + inversions f s c + inversions g (s.image f) c') := by
  have hf : Set.InjOn f s := fun x hx y hy h => hgf hx hy (congrArg g h)
  have h₁ : inversions g (s.image f) c' =
      ∑ x ∈ s, ∑ y ∈ s, if f x < f y ∧ g (f y) < g (f x) then c x y else 0 := by
    unfold inversions
    rw [sum_image hf]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_image hf]
    exact sum_congr rfl fun y hy => by rw [hc' x hx y hy]
  have h₂ : ∑ x ∈ s, ∑ y ∈ s, (if f x < f y ∧ g (f y) < g (f x) then c x y else 0) =
      ∑ x ∈ s, ∑ y ∈ s, (if x < y ∧ f x < f y ∧ g (f y) < g (f x) then c x y else 0) +
        ∑ x ∈ s, ∑ y ∈ s, if x < y ∧ f y < f x ∧ g (f x) < g (f y) then c x y else 0 := by
    rw [sum_comm (f := fun x y => if x < y ∧ f y < f x ∧ g (f x) < g (f y) then c x y else 0),
      ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt, hc x y]
  rw [h₁, h₂]
  unfold inversions
  refine ⟨∑ x ∈ s, ∑ y ∈ s, if x < y ∧ (f y < f x ∨ g (f y) < g (f x)) then c x y else 0, ?_⟩
  simp only [← sum_add_distrib, Function.comp_apply]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  by_cases h : x < y
  · have h₃ : f x ≠ f y := fun h' => h.ne (hf hx hy h')
    have h₄ : g (f x) ≠ g (f y) := fun h' => h.ne (hgf hx hy h')
    rcases h₃.lt_or_gt with h₅ | h₅ <;> rcases h₄.lt_or_gt with h₆ | h₆ <;>
      simp [h, h₅, h₅.not_gt, h₆, h₆.not_gt]
  · simp [h]

theorem inversions_id (s : Finset ι) (c : ι → ι → ℕ) : inversions id s c = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h => h.1.not_gt h.2

end Inversions

namespace ProductComplex

universe u

variable {V V' V'' W W' W'' : Type u} [LinearOrder V] [LinearOrder V'] [LinearOrder V'']
  [LinearOrder W] [LinearOrder W'] [LinearOrder W'']

private theorem neg_one_pow_eq_of_add {a b k l : ℕ} (h : a + 2 * k = b + 2 * l) :
    (-1 : ℤ) ^ a = (-1) ^ b := by
  have h₁ : ∀ m n : ℕ, (-1 : ℤ) ^ (m + 2 * n) = (-1) ^ m := fun m n => by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← h₁ a k, h, h₁]

/-! ### Maps of the vertices -/

section Map

variable [Fintype V] {f : W → W'} {η : V → NonemptyFinset W} {v : V} {w : W}

/-- The sign of a map `f` of the vertices on the cell `η`: `(-1)^m`, where `m` is the number of the
pairs `x < y` in a factor of `η` with `f y < f x`. If `f` is injective on the factors, this is the
effect of `f` on the standard orientations. -/
def mapSign (f : W → W') (η : V → NonemptyFinset W) : ℤ :=
  (-1) ^ ∑ v, inversions f (η v).1 fun _ _ => 1

/-- The sign of a facet and the sign of a map. -/
theorem facetSign_mul_mapSign (f : W → W') (h : 1 < #(η v).1) (hw : w ∈ (η v).1) :
    facetSign η v w * mapSign f (del η v w) =
      (-1) ^ (#{x ∈ (η v).1 | f x < f w} + #{x ∈ (η v).1 | x < w ∧ f x = f w} +
        ∑ u with u < v, (#(η u).1 - 1)) * mapSign f η := by
  have h₁ : ∑ u, inversions f (η u).1 (fun _ _ => 1) =
      ∑ u, inversions f (del η v w u).1 (fun _ _ => 1) +
        ∑ x ∈ (η v).1, if x < w ∧ f w < f x ∨ w < x ∧ f x < f w then 1 else 0 := by
    rw [← add_sum_erase univ _ (mem_univ v),
      ← add_sum_erase univ (fun u => inversions f (del η v w u).1 fun _ _ => 1) (mem_univ v),
      inversions_eq_erase (fun _ _ => rfl) hw, coe_del_self h,
      show ∑ u ∈ univ.erase v, inversions f (η u).1 (fun _ _ => 1) =
        ∑ u ∈ univ.erase v, inversions f (del η v w u).1 (fun _ _ => 1) from
        sum_congr rfl fun u hu => by rw [del_of_ne (ne_of_mem_erase hu) w]]
    exact add_right_comm _ _ _
  have h₂ := sum_inversion_add f (η v).1 (fun _ => 1) w
  simp only [← card_eq_sum_ones] at h₂
  unfold facetSign facetExponent mapSign
  rw [← pow_add, ← pow_add, h₁]
  refine neg_one_pow_eq_of_add (k := #{x ∈ (η v).1 | w < x ∧ f x < f w}) (l := 0) ?_
  omega

/-- If `f` is injective on the factor `η v`, the sign of the facet of the image given by `f w` is
the sign of the facet given by `w`, up to the signs of `f`. -/
theorem facetSign_mapCell (hf : ∀ u, Set.InjOn f (η u).1) (h : 1 < #(η v).1) (hw : w ∈ (η v).1) :
    mapSign f η * facetSign (mapCell V f η) v (f w) =
      facetSign η v w * mapSign f (del η v w) := by
  have h₁ : #{x ∈ (mapCell V f η v).1 | x < f w} = #{x ∈ (η v).1 | f x < f w} := by
    rw [mapCell_apply, NonemptyFinset.coe_image, filter_image,
      card_image_of_injOn ((hf v).mono (coe_subset.2 (filter_subset _ _)))]
  have h₂ : #{x ∈ (η v).1 | x < w ∧ f x = f w} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x hx h' => h'.1.ne (hf v hx hw h'.2)
  have h₃ : ∀ u, #(mapCell V f η u).1 = #(η u).1 := fun u => by
    rw [mapCell_apply, NonemptyFinset.coe_image, card_image_of_injOn (hf u)]
  rw [facetSign_mul_mapSign f h hw, h₂, add_zero, facetSign, facetExponent, h₁, mul_comm]
  simp only [h₃]

/-- If `f x = f w` for two consecutive elements `x < w` of a fibre, the two facets have opposite
signs. -/
theorem facetSign_mul_mapSign_of_eq {x : W} (h : 1 < #(η v).1) (hx : x ∈ (η v).1)
    (hw : w ∈ (η v).1) (hlt : x < w) (hf : f x = f w)
    (hmax : ∀ y ∈ (η v).1, y < w → f y = f w → y ≤ x) :
    facetSign η v w * mapSign f (del η v w) = -(facetSign η v x * mapSign f (del η v x)) := by
  have h₁ : #{y ∈ (η v).1 | y < w ∧ f y = f w} = #{y ∈ (η v).1 | y < x ∧ f y = f x} + 1 := by
    have h₂ : {y ∈ (η v).1 | y < w ∧ f y = f w} =
        insert x {y ∈ (η v).1 | y < x ∧ f y = f x} := by
      ext y
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        rcases (hmax y h₁ h₂ h₃).eq_or_lt with h₄ | h₄
        · exact Or.inl h₄
        · exact Or.inr ⟨h₁, h₄, h₃.trans hf.symm⟩
      · rintro (rfl | ⟨h₁, h₂, h₃⟩)
        · exact ⟨hx, hlt, hf⟩
        · exact ⟨h₁, h₂.trans hlt, h₃.trans hf⟩
    rw [h₂, card_insert_of_notMem fun h' => lt_irrefl _ (mem_filter.1 h').2.1]
  rw [facetSign_mul_mapSign f h hw, facetSign_mul_mapSign f h hx, h₁, hf]
  ring

omit [LinearOrder V] in
theorem mapSign_mul_self (f : W → W') (η : V → NonemptyFinset W) :
    mapSign f η * mapSign f η = 1 := by
  rw [mapSign, ← mul_pow]
  norm_num

omit [LinearOrder V] in
@[simp] theorem mapSign_id (η : V → NonemptyFinset W) : mapSign id η = 1 := by
  simp [mapSign, inversions_id]

omit [LinearOrder V] in
/-- If all factors have one element, the sign is `1`. -/
theorem mapSign_of_dim_eq_zero (f : W → W') (hd : dim η = 0) : mapSign f η = 1 := by
  rw [mapSign, sum_eq_zero, pow_zero]
  intro v _
  obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm
    (Nat.sub_eq_zero_iff_le.1 (sum_eq_zero_iff.1 hd v (mem_univ v))) (η v).2.card_pos)
  simp [inversions, hx]

omit [LinearOrder V] in
/-- **Composition**: the signs are multiplicative if `g ∘ f` is injective on the factors. -/
theorem mapSign_comp {g : W' → W''} (h : ∀ v, Set.InjOn (g ∘ f) (η v).1) :
    mapSign (g ∘ f) η = mapSign f η * mapSign g (mapCell V f η) := by
  have h₁ := fun v => even_inversions_comp (h v) (c := fun _ _ => 1) (fun _ _ => rfl)
    (c' := fun _ _ => 1) fun _ _ _ _ => rfl
  choose k hk using h₁
  unfold mapSign
  rw [← pow_add, ← sum_add_distrib]
  refine neg_one_pow_eq_of_add (k := ∑ v, (inversions f (η v).1 (fun _ _ => 1) +
    inversions g (mapCell V f η v).1 fun _ _ => 1)) (l := ∑ v, k v) ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have := hk v
  rw [mapCell_apply, NonemptyFinset.coe_image]
  omega

end Map

/-! ### Maps of the factors -/

section Comap

variable [Fintype V] [Fintype V'] [Fintype V''] {g : V → V'} {η : V' → NonemptyFinset W} {v : V}
  {w : W}

/-- The sign of a map `g` of the indices on the cell `η`: `(-1)^m`, where `m` is the sum of the
products of the dimensions of the factors `η (g u)` and `η (g v)` over the pairs `u < v` with
`g v < g u`. If `g` is a bijection, this is the effect of `g` on the standard orientations. -/
def comapSign (g : V → V') (η : V' → NonemptyFinset W) : ℤ :=
  (-1) ^ inversions g univ fun u v => (#(η (g u)).1 - 1) * (#(η (g v)).1 - 1)

/-- The sign of a facet and the sign of a permutation of the factors, if all factors that are
omitted are vertices. -/
theorem facetSign_mul_comapSign (hg : Function.Injective g)
    (hη : ∀ u, u ∉ Set.range g → #(η u).1 = 1) (h : 1 < #(η (g v)).1) (hw : w ∈ (η (g v)).1) :
    facetSign η (g v) w * comapSign g (del η (g v) w) =
      comapSign g η * facetSign (comapCell g W η) v w := by
  classical
  have hdel : ∀ u ≠ v, del η (g v) w (g u) = η (g u) := fun u hu =>
    del_of_ne (fun h' => hu (hg h')) w
  have h₁ := inversions_eq_erase (f := g) (c := fun u v => (#(η (g u)).1 - 1) * (#(η (g v)).1 - 1))
    (fun _ _ => mul_comm _ _) (mem_univ v)
  have h₂ := inversions_eq_erase (f := g) (c := fun u u' => (#(del η (g v) w (g u)).1 - 1) *
    (#(del η (g v) w (g u')).1 - 1)) (fun _ _ => mul_comm _ _) (mem_univ v)
  have h₃ : inversions g (univ.erase v) (fun u u' => (#(del η (g v) w (g u)).1 - 1) *
      (#(del η (g v) w (g u')).1 - 1)) = inversions g (univ.erase v) fun u v =>
        (#(η (g u)).1 - 1) * (#(η (g v)).1 - 1) :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
      dsimp only
      rw [hdel x (ne_of_mem_erase hx), hdel y (ne_of_mem_erase hy)]
  have h₄ : ∀ x : V, (if x < v ∧ g v < g x ∨ v < x ∧ g x < g v then
      (#(del η (g v) w (g v)).1 - 1) * (#(del η (g v) w (g x)).1 - 1) else 0) +
      (if x < v ∧ g v < g x ∨ v < x ∧ g x < g v then #(η (g x)).1 - 1 else 0) =
      if x < v ∧ g v < g x ∨ v < x ∧ g x < g v then
        (#(η (g v)).1 - 1) * (#(η (g x)).1 - 1) else 0 := fun x => by
    split_ifs with hx
    · have hne : x ≠ v := by
        rintro rfl
        simp at hx
      have := card_del_self h hw
      rw [hdel x hne, ← this, Nat.add_sub_cancel, ← Nat.succ_mul]
      congr 1
      have := (del η (g v) w (g v)).2.card_pos
      omega
    · rfl
  have h₅ := sum_congr rfl fun x (_ : x ∈ univ) => h₄ x
  rw [sum_add_distrib] at h₅
  have h₆ := sum_inversion_add g univ (fun x => #(η (g x)).1 - 1) v
  have h₇ : ∑ x with x < v ∧ g x = g v, (#(η (g x)).1 - 1) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    exact absurd (hg (mem_filter.1 hx).2.2) (mem_filter.1 hx).2.1.ne
  have h₈ : ∑ u with u < g v, (#(η u).1 - 1) = ∑ x with g x < g v, (#(η (g x)).1 - 1) := by
    rw [← sum_image (s := univ.filter fun x => g x < g v) (f := fun u => #(η u).1 - 1) hg.injOn]
    refine (sum_subset (fun u hu => ?_) fun u hu hu' => ?_).symm
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    · rw [hη u, Nat.sub_self]
      rintro ⟨x, rfl⟩
      exact hu' (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩, rfl⟩)
  unfold comapSign facetSign facetExponent
  rw [← pow_add, ← pow_add, h₈]
  simp only [comapCell_apply]
  refine neg_one_pow_eq_of_add
    (k := ∑ x, if x < v ∧ g v < g x ∨ v < x ∧ g x < g v then #(η (g x)).1 - 1 else 0)
    (l := ∑ x with v < x ∧ g x < g v, (#(η (g x)).1 - 1)) ?_
  omega

omit [Fintype V'] [LinearOrder W] in
theorem comapSign_mul_self (g : V → V') (η : V' → NonemptyFinset W) :
    comapSign g η * comapSign g η = 1 := by
  rw [comapSign, ← mul_pow]
  norm_num

omit [LinearOrder W] in
@[simp] theorem comapSign_id (η : V → NonemptyFinset W) : comapSign id η = 1 := by
  simp [comapSign, inversions_id]

omit [LinearOrder W] in
/-- If all factors are vertices, the sign is `1`. -/
theorem comapSign_of_dim_eq_zero (g : V → V') (hd : dim η = 0) : comapSign g η = 1 := by
  rw [comapSign, inversions, sum_eq_zero, pow_zero]
  intro v _
  refine sum_eq_zero fun u _ => ?_
  rw [sum_eq_zero_iff.1 hd (g v) (mem_univ _), zero_mul, ite_self]

omit [Fintype V'] [LinearOrder W] in
/-- The sign depends only on the factors with index in the range of `g`. -/
theorem comapSign_congr {θ : V' → NonemptyFinset W} (h : ∀ v, #(η (g v)).1 = #(θ (g v)).1) :
    comapSign g η = comapSign g θ := by
  simp only [comapSign, h]

omit [LinearOrder W] [Fintype V''] in
/-- **Composition**: the signs are multiplicative for injective maps. -/
theorem comapSign_comp {g' : V' → V''} (hg' : Function.Injective g')
    (hg : Function.Injective g) (η : V'' → NonemptyFinset W)
    (hη : ∀ u, u ∉ Set.range g → #(η (g' u)).1 = 1) :
    comapSign (g' ∘ g) η = comapSign g' η * comapSign g (comapCell g' W η) := by
  classical
  obtain ⟨k, hk⟩ := even_inversions_comp (f := g) (g := g') (s := univ) (hg'.comp hg).injOn
    (c := fun u v => (#(η (g' (g u))).1 - 1) * (#(η (g' (g v))).1 - 1)) (fun _ _ => mul_comm _ _)
    (c' := fun u v => (#(η (g' u)).1 - 1) * (#(η (g' v)).1 - 1)) fun _ _ _ _ => rfl
  have h : inversions g' univ (fun u v => (#(η (g' u)).1 - 1) * (#(η (g' v)).1 - 1)) =
      inversions g' (univ.image g) fun u v => (#(η (g' u)).1 - 1) * (#(η (g' v)).1 - 1) := by
    have h₀ : ∀ u ∉ univ.image g, #(η (g' u)).1 - 1 = 0 := fun u hu => by
      rw [hη u, Nat.sub_self]
      rintro ⟨x, rfl⟩
      exact hu (mem_image_of_mem _ (mem_univ _))
    unfold inversions
    refine Eq.symm ((sum_congr rfl fun x _ => ?_).trans (sum_subset (subset_univ _) ?_))
    · refine sum_subset (subset_univ _) fun y _ hy => ?_
      dsimp only
      rw [h₀ y hy, mul_zero, ite_self]
    · intro x _ hx
      refine sum_eq_zero fun y _ => ?_
      dsimp only
      rw [h₀ x hx, zero_mul, ite_self]
  unfold comapSign
  rw [← pow_add, h]
  refine neg_one_pow_eq_of_add (k := inversions g univ (fun u v => (#(η (g' (g u))).1 - 1) *
    (#(η (g' (g v))).1 - 1)) + inversions g' (univ.image g) fun u v =>
      (#(η (g' u)).1 - 1) * (#(η (g' v)).1 - 1)) (l := k) ?_
  simp only [comapCell_apply, Function.comp_apply]
  omega

end Comap

end ProductComplex

end TopComb
