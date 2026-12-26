module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import TauCeti.GroupTheory.Coxeter.Parabolic
public import TopComb.Arrangement.Deligne.Groupoid
public import TopComb.CoxeterComplex.Parabolic

/-!
# The galleries of a Coxeter group

Let `(W, S)` be a Coxeter system with length function `ℓ`. The set `W` with the metric
`d u v = ℓ (u⁻¹ v)` is the set of the chambers of the Coxeter complex. Two elements are adjacent if
and only if they differ by the multiplication with a simple reflection on the right, so a positive
gallery is a word in the simple reflections together with a starting point, and it is minimal if and
only if the word is reduced.

The local joins of this metric come from the minimal representatives of the cosets of the parabolic
subgroups of rank two, for every Coxeter group. If the group has a longest element `w₀`, for example
if it is finite, then `u ↦ u w₀` is an antipodal map. So the theory of the galleries of simplicial
arrangements applies to finite Coxeter groups without the choice of a linear representation.

## Main definitions and results

* `Gallery.Chambers cs`: the set `W` with the metric `ℓ (u⁻¹ v)`;
* `Gallery.Chambers.adj_iff`: the adjacent elements are `u` and `u s` for a simple reflection `s`;
* the instances of `Gallery.HasLocalJoins` for all Coxeter systems and, noncomputably, of
  `Gallery.HasAntipode` for the finite ones;
* `Gallery.Chambers.eval`: for elements of a monoid that satisfy the braid relations, the product
  along a positive gallery depends only on the class of the gallery, by Matsumoto's theorem.

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* E. Brieskorn, K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245–271.
* H. Matsumoto, *Générateurs et relations des groupes de Weyl généralisés*, C. R. Acad. Sci. Paris
  258 (1964), 3419–3422.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.Gallery

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The elements of a Coxeter group as the chambers of the Coxeter complex. -/
@[ext] structure Chambers (cs : CoxeterSystem M W) where
  /-- The element of the group. -/
  elt : W

namespace Chambers

variable (cs : CoxeterSystem M W)

/-- The metric `d u v = ℓ (u⁻¹ v)`. -/
noncomputable instance : GalleryMetric (Chambers cs) where
  d u v := cs.length (u.elt⁻¹ * v.elt)
  d_self u := by rw [inv_mul_cancel, cs.length_one]
  eq_of_d_eq_zero h := Chambers.ext (inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 h))
  d_comm u v := by rw [← cs.length_inv, mul_inv_rev, inv_inv]
  d_triangle u v w := by
    have h := cs.length_mul_le (u.elt⁻¹ * v.elt) (v.elt⁻¹ * w.elt)
    rwa [mul_assoc, mul_inv_cancel_left] at h

variable {cs} {u v w : Chambers cs}

theorem d_mk (u v : W) : d (mk (cs := cs) u) (mk v) = cs.length (u⁻¹ * v) := rfl

/-- The multiplication on the left with an element of the group is an isometry. -/
theorem d_mul_left (w u v : W) :
    d (mk (cs := cs) (w * u)) (mk (w * v)) = d (mk (cs := cs) u) (mk v) := by
  rw [d_mk, d_mk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The betweenness in terms of additivity of the length. -/
theorem btw_mul (u x y : W) :
    Btw (mk (cs := cs) u) (mk (u * x)) (mk (u * x * y)) ↔
      cs.length (x * y) = cs.length x + cs.length y := by
  rw [Btw, d_mk, d_mk, d_mk, inv_mul_cancel_left, inv_mul_cancel_left, mul_assoc,
    inv_mul_cancel_left, eq_comm]

theorem d_mul_simple (u : W) (i : B) : d (mk (cs := cs) u) (mk (u * cs.simple i)) = 1 := by
  rw [d_mk, inv_mul_cancel_left, cs.length_simple]

theorem adj_of_d_eq_one (h : d u v = 1) : Adj u v := by
  refine ⟨fun h' => by simp [h'] at h, fun E hE => ?_⟩
  have h1 : d u E + d E v = 1 := hE.trans h
  rcases Nat.eq_zero_or_pos (d u E) with h2 | h2
  · exact .inl (eq_of_d_eq_zero h2).symm
  · exact .inr (eq_of_d_eq_zero (by omega))

theorem adj_mul_simple (u : W) (i : B) : Adj (mk (cs := cs) u) (mk (u * cs.simple i)) :=
  adj_of_d_eq_one (d_mul_simple u i)

/-- If `s` is a descent, then `u s` is before `v` on a geodesic from `u`. -/
theorem btw_mul_simple {u v : W} {i : B} :
    Btw (mk (cs := cs) u) (mk (u * cs.simple i)) (mk v) ↔ cs.IsLeftDescent (u⁻¹ * v) i := by
  rw [cs.isLeftDescent_iff, Btw, d_mul_simple, d_mk, d_mk, mul_inv_rev, cs.inv_simple, mul_assoc,
    add_comm]

theorem btw_simple_mul {u v : W} {i : B} :
    Btw (mk (cs := cs) (u * cs.simple i)) (mk u) (mk v) ↔ ¬ cs.IsLeftDescent (u⁻¹ * v) i := by
  rw [cs.not_isLeftDescent_iff, Btw, d_comm, d_mul_simple, d_mk, d_mk, mul_inv_rev, cs.inv_simple,
    mul_assoc, add_comm, eq_comm]

/-- Two elements are adjacent if and only if they differ by a simple reflection on the right. -/
theorem adj_iff {u v : W} : Adj (mk (cs := cs) u) (mk v) ↔ ∃ i, v = u * cs.simple i := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (w := u⁻¹ * v)
      fun h' => h.1 (Chambers.ext (inv_mul_eq_one.1 h'))
    refine ⟨i, ((mk.inj ((h.2 _ (btw_mul_simple.2 hi)).resolve_left fun h' => ?_))).symm⟩
    have h1 := d_mul_simple (cs := cs) u i
    rw [h', d_self] at h1
    omega
  · rintro ⟨i, rfl⟩
    exact adj_mul_simple u i

/-- **Local joins of chambers.** For a descent of an element at two simple reflections, the join is
given by the minimal representative of the coset of the parabolic subgroup of rank two. -/
instance : HasLocalJoins (Chambers cs) where
  exists_join := by
    rintro ⟨F⟩ ⟨Z⟩ ⟨X⟩ ⟨Y⟩ hX hY hZX hZY
    obtain ⟨i, rfl⟩ := adj_iff.1 hX.symm
    obtain ⟨j, rfl⟩ := adj_iff.1 hY.symm
    let J : Set B := {i, j}
    have hi : i ∈ J := .inl rfl
    have hj : j ∈ J := .inr rfl
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul J (Z⁻¹ * F)
    simp only at hu hv huv
    obtain rfl : F = Z * u * v := by rw [mul_assoc, ← huv, mul_inv_cancel_left]
    have hbtw : ∀ k ∈ J, Btw (mk (cs := cs) Z) (mk (Z * u * v * cs.simple k)) (mk (Z * u * v)) →
        Btw (mk (cs := cs) (Z * u)) (mk (Z * u * v * cs.simple k)) (mk (Z * u * v)) := by
      intro k hk h
      have h1 := cs.length_mul_of_isMinimalCosetRep hu hv
      have h2 := cs.length_mul_of_isMinimalCosetRep hu
        (mul_mem hv (cs.simple_mem_parabolic hk))
      have h3 : d (mk (cs := cs) (Z * u * v * cs.simple k)) (mk (Z * u * v)) = 1 := by
        rw [d_comm, d_mul_simple]
      rw [Btw, h3, d_mk, d_mk,
        show Z⁻¹ * (Z * u * v * cs.simple k) = u * (v * cs.simple k) by group,
        show Z⁻¹ * (Z * u * v) = u * v by group] at h
      rw [Btw, h3, d_mk, d_mk,
        show (Z * u)⁻¹ * (Z * u * v * cs.simple k) = v * cs.simple k by group,
        show (Z * u)⁻¹ * (Z * u * v) = v by group]
      omega
    refine ⟨mk (Z * u), (btw_mul Z u v).2 (cs.length_mul_of_isMinimalCosetRep hu hv),
      hbtw i hi hZX, hbtw j hj hZY, fun ⟨x⟩ h1 h2 => ?_⟩
    have h3 := (btw_mul (cs := cs) (Z * u) v ((Z * u * v)⁻¹ * x)).2
      (cs.length_mul_of_forall_not_isLeftDescent hv fun k hk => by
        rcases hk with rfl | rfl
        · exact btw_simple_mul.1 h1
        · exact btw_simple_mul.1 h2)
    rwa [mul_inv_cancel_left] at h3

/-- **The antipodal map** `u ↦ u w₀` for a longest element `w₀`. -/
abbrev hasAntipodeOfIsLongest {w₀ : W} (h : cs.IsLongest w₀) : HasAntipode (Chambers cs) where
  opp u := ⟨u.elt * w₀⟩
  d_opp := by
    rintro ⟨u⟩ ⟨v⟩
    have h1 := h.length_mul_add_length (w₀ * (u⁻¹ * v))
    have h2 := h.length_mul_left_add_length (u⁻¹ * v)
    rw [d_mk, d_mk, mul_inv_rev, h.inv_eq,
      show w₀ * u⁻¹ * (v * w₀) = w₀ * (u⁻¹ * v) * w₀ by group]
    omega
  btw_opp := by
    rintro ⟨u⟩ ⟨v⟩
    have h1 := h.length_mul_add_length (v⁻¹ * u)
    have h2 : cs.length (v⁻¹ * u) = cs.length (u⁻¹ * v) := by
      rw [← cs.length_inv, mul_inv_rev, inv_inv]
    change cs.length (u⁻¹ * v) + cs.length (v⁻¹ * (u * w₀)) = cs.length (u⁻¹ * (u * w₀))
    rw [← mul_assoc, inv_mul_cancel_left]
    omega

/-- A finite Coxeter group has a longest element. -/
noncomputable instance [Finite W] : HasAntipode (Chambers cs) :=
  hasAntipodeOfIsLongest (Coxeter.exists_isLongest cs).choose_spec

instance [Finite W] : Finite (Chambers cs) := Finite.of_injective elt fun _ _ => Chambers.ext

/-! ### Products along galleries -/

section Eval

variable {N : Type*} [Monoid N] (cs) (f : B → N)
  (hf : ∀ i j, ((CoxeterSystem.braidWord M i j).map f).prod =
    ((CoxeterSystem.braidWord M j i).map f).prod)

/-- The product of the elements `f i` along a reduced word, by Matsumoto's theorem. -/
noncomputable def reducedProd : W → N :=
  (TauCeti.existsUnique_reducedWordLift cs f hf).choose

theorem reducedProd_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    reducedProd cs f hf (cs.wordProd ω) = (ω.map f).prod :=
  (TauCeti.existsUnique_reducedWordLift cs f hf).choose_spec.1 ω hω

@[simp] theorem reducedProd_one : reducedProd cs f hf 1 = 1 := by
  have h := reducedProd_wordProd cs f hf (ω := []) (by simp [CoxeterSystem.IsReduced])
  simpa using h

@[simp] theorem reducedProd_simple (i : B) : reducedProd cs f hf (cs.simple i) = f i := by
  have h := reducedProd_wordProd cs f hf (ω := [i]) (by simp [CoxeterSystem.IsReduced])
  simpa using h

theorem reducedProd_mul {u v : W} (h : cs.length (u * v) = cs.length u + cs.length v) :
    reducedProd cs f hf (u * v) = reducedProd cs f hf u * reducedProd cs f hf v := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω', hω', rfl⟩ := cs.exists_isReduced v
  rw [← cs.wordProd_append, hω.eq, hω'.eq, ← List.length_append] at h
  rw [← cs.wordProd_append, reducedProd_wordProd cs f hf h, reducedProd_wordProd cs f hf hω,
    reducedProd_wordProd cs f hf hω', List.map_append, List.prod_append]

/-- The product along a gallery. -/
noncomputable def pathEval {C : Graph (Chambers cs)} :
    ∀ {D : Graph (Chambers cs)}, Quiver.Path C D → N
  | _, .nil => 1
  | D, .cons (b := E) p _ => pathEval p *
    reducedProd cs f hf ((elt (cs := cs) E)⁻¹ * elt (cs := cs) D)

theorem pathEval_comp {C D E : Graph (Chambers cs)} (p : Quiver.Path C D) (q : Quiver.Path D E) :
    pathEval cs f hf (p.comp q) = pathEval cs f hf p * pathEval cs f hf q := by
  induction q with
  | nil => exact (mul_one _).symm
  | cons q e ih => simp only [Quiver.Path.comp_cons, pathEval, ih, mul_assoc]

theorem pathEval_eq {C D : Graph (Chambers cs)} (p : Quiver.Path C D)
    (h : pathWeight p = d (R := Chambers cs) C D) :
    pathEval cs f hf p = reducedProd cs f hf ((elt (cs := cs) C)⁻¹ * elt (cs := cs) D) := by
  induction p with
  | nil => rw [inv_mul_cancel, reducedProd_one, pathEval]
  | @cons E D p e ih =>
    have h1 := d_le_pathWeight p
    have h2 := d_triangle (R := Chambers cs) C E D
    have h3 : pathWeight p + d (R := Chambers cs) E D = d (R := Chambers cs) C D := h
    have h4 : (elt (cs := cs) C)⁻¹ * elt (cs := cs) E * ((elt (cs := cs) E)⁻¹ * elt (cs := cs) D) =
        (elt (cs := cs) C)⁻¹ * elt (cs := cs) D := by group
    rw [pathEval, ih (by omega), ← reducedProd_mul, h4]
    rw [h4]
    change d (R := Chambers cs) C D = d (R := Chambers cs) C E + d (R := Chambers cs) E D
    omega

/-- **The product along a positive gallery** of elements that satisfy the braid relations. -/
noncomputable def eval {X Y : Positive (Chambers cs)} (g : X ⟶ Y) : N :=
  Quot.lift (fun p : Quiver.Path (V := Graph (Chambers cs)) X.as Y.as => pathEval cs f hf p) (by
    rintro _ _ ⟨a, b, u, m₁, m₂, v, h⟩
    have h1 := (pathEval_comp cs f hf u (m₁.comp v)).trans
      (congrArg _ (pathEval_comp cs f hf m₁ v))
    have h2 := (pathEval_comp cs f hf u (m₂.comp v)).trans
      (congrArg _ (pathEval_comp cs f hf m₂ v))
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [pathEval_eq cs f hf m₁ h.1, pathEval_eq cs f hf m₂ h.2]) g

theorem eval_cls {C D : Chambers cs} (p : Quiver.Path (V := Graph (Chambers cs)) C D) :
    eval cs f hf (cls p) = pathEval cs f hf p := rfl

@[simp] theorem eval_id (X : Positive (Chambers cs)) : eval cs f hf (𝟙 X) = 1 := rfl

@[simp] theorem eval_comp {X Y Z : Positive (Chambers cs)} (g : X ⟶ Y) (h : Y ⟶ Z) :
    eval cs f hf (g ≫ h) = eval cs f hf g * eval cs f hf h := by
  obtain ⟨p, rfl⟩ := cls_surjective g
  obtain ⟨q, rfl⟩ := cls_surjective h
  exact pathEval_comp cs f hf p q

@[simp] theorem eval_geod (C D : Chambers cs) :
    eval cs f hf (geod C D) = reducedProd cs f hf (C.elt⁻¹ * D.elt) :=
  pathEval_eq cs f hf _ (exists_geodesic C D).choose_spec

end Eval

section GalEval

variable {G : Type*} [Group G] (cs) (f : B → G)
  (hf : ∀ i j, ((CoxeterSystem.braidWord M i j).map f).prod =
    ((CoxeterSystem.braidWord M j i).map f).prod)

/-- The products along positive galleries as a functor. -/
noncomputable def evalFunctor : Positive (Chambers cs) ⥤ SingleObj Gᵐᵒᵖ where
  obj _ := SingleObj.star _
  map g := MulOpposite.op (eval cs f hf g)
  map_id _ := rfl
  map_comp g h := congrArg MulOpposite.op (eval_comp cs f hf g h)

/-- **The product along a morphism of the groupoid of galleries** of elements of a group that
satisfy the braid relations. -/
noncomputable def galEval {X Y : Gal (Chambers cs)} (g : X ⟶ Y) : G :=
  MulOpposite.unop ((FreeGroupoid.lift (evalFunctor cs f hf)).map g)

@[simp] theorem galEval_gmk {C D : Chambers cs} (g : pt C ⟶ pt D) :
    galEval cs f hf (gmk g) = eval cs f hf g := by
  rw [galEval, gmk, FreeGroupoid.lift_map_homMk]
  rfl

@[simp] theorem galEval_id (X : Gal (Chambers cs)) : galEval cs f hf (𝟙 X) = 1 := by
  rw [galEval, CategoryTheory.Functor.map_id]
  rfl

@[simp] theorem galEval_comp {X Y Z : Gal (Chambers cs)} (g : X ⟶ Y) (h : Y ⟶ Z) :
    galEval cs f hf (g ≫ h) = galEval cs f hf g * galEval cs f hf h := by
  rw [galEval, Functor.map_comp]
  rfl

@[simp] theorem galEval_inv {X Y : Gal (Chambers cs)} (g : X ⟶ Y) :
    galEval cs f hf (inv g) = (galEval cs f hf g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← galEval_comp, IsIso.inv_hom_id, galEval_id]

end GalEval

end Chambers

end TopComb.Gallery
