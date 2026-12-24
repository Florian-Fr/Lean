module

public import TauCeti.Geometry.Convex.ConvexSpace.Defs
public import TopComb.Trisp.Realization

/-!
# The open simplices of a trisp

Every point of the space of a trisp lies in exactly one open simplex, and has unique barycentric
coordinates there (`TopComb.GluingData.cellEquiv`). A trisp is regular exactly when every closed
simplex is mapped injectively to the space (`TopComb.GluingData.isRegular_iff_injective_point`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 2.3.1.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity

open scoped Simplicial

namespace TopComb

/-- A point of the standard simplex is interior if all its barycentric coordinates are
positive. -/
def IsInterior {n : ℕ} (t : StdSimplex ℝ (Fin (n + 1))) : Prop := ∀ i, 0 < t.weights i

theorem IsInterior.support_map {m n : ℕ} {u : StdSimplex ℝ (Fin (m + 1))} (hu : IsInterior u)
    {f : ⦋m⦌ ⟶ ⦋n⦌} (hf : Function.Injective f.toOrderHom) (j : Fin (n + 1)) :
    (u.map f.toOrderHom).weights j ≠ 0 ↔ j ∈ Set.range f.toOrderHom := by
  constructor
  · intro h
    by_contra hj
    exact h (Finsupp.mapDomain_of_notMem_range _ _ hj)
  · rintro ⟨i, rfl⟩
    rw [StdSimplex.weights_map_apply_of_injective hf]
    exact (hu i).ne'

/-- Every point of a standard simplex is an interior point of a face. -/
theorem exists_isInterior_map {n : ℕ} (t : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono f) (u : StdSimplex ℝ (Fin (m + 1))),
      IsInterior u ∧ u.map f.toOrderHom = t := by
  obtain ⟨m, hm⟩ : ∃ m, t.weights.support.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr t.support_weights_nonempty)
  let e : Fin (m + 1) ↪o Fin (n + 1) := t.weights.support.orderEmbOfFin hm
  have hr : Set.range e = t.weights.support := Finset.range_orderEmbOfFin _ hm
  refine ⟨m, SimplexCategory.mkHom e.toOrderHom,
    SimplexCategory.mono_iff_injective.mpr e.injective,
    StdSimplex.comap e.injective t hr.ge, fun i => ?_, StdSimplex.map_comap e.injective t hr.ge⟩
  rw [StdSimplex.weights_comap_apply]
  have hi : e i ∈ (t.weights.support : Set (Fin (n + 1))) := hr ▸ Set.mem_range_self i
  exact lt_of_le_of_ne (StdSimplex.weights_nonneg _) (Ne.symm (by simpa using hi))

/-- Injective simplicial operators with the same image agree up to the identification of their
sources. -/
theorem exists_isIso_of_range_eq {m k n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} {g : ⦋k⦌ ⟶ ⦋n⦌} [Mono f] [Mono g]
    (hr : Set.range f.toOrderHom = Set.range g.toOrderHom) :
    ∃ (i : ⦋m⦌ ⟶ ⦋k⦌) (_ : IsIso i), i ≫ g = f := by
  have hf : Function.Injective f.toOrderHom := SimplexCategory.mono_iff_injective.mp ‹_›
  have hg : Function.Injective g.toOrderHom := SimplexCategory.mono_iff_injective.mp ‹_›
  obtain rfl : m = k := by
    have h2 := congrArg Set.ncard hr
    rw [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ hf,
      Set.ncard_image_of_injective _ hg, Set.ncard_univ, Set.ncard_univ, Nat.card_fin,
      Nat.card_fin] at h2
    exact Nat.succ_injective h2
  refine ⟨𝟙 _, inferInstance, ?_⟩
  rw [Category.id_comp]
  ext i : 3
  exact congrFun ((g.toOrderHom.monotone.strictMono_of_injective hg).range_inj_of_wellFoundedLT
    (f.toOrderHom.monotone.strictMono_of_injective hf) |>.mp hr.symm) i

/-- The face of which a point is an interior point is unique. -/
theorem isInterior_map_unique {m k n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} {g : ⦋k⦌ ⟶ ⦋n⦌} [Mono f] [Mono g]
    {u : StdSimplex ℝ (Fin (m + 1))} {v : StdSimplex ℝ (Fin (k + 1))} (hu : IsInterior u)
    (hv : IsInterior v) (h : u.map f.toOrderHom = v.map g.toOrderHom) :
    ∃ (i : ⦋m⦌ ⟶ ⦋k⦌) (_ : IsIso i), i ≫ g = f ∧ u.map i.toOrderHom = v := by
  have hf : Function.Injective f.toOrderHom := SimplexCategory.mono_iff_injective.mp ‹_›
  have hg : Function.Injective g.toOrderHom := SimplexCategory.mono_iff_injective.mp ‹_›
  have hr : Set.range f.toOrderHom = Set.range g.toOrderHom := by
    ext j
    rw [← hu.support_map hf, h, hv.support_map hg]
  obtain ⟨i, hi, rfl⟩ := exists_isIso_of_range_eq hr
  refine ⟨i, hi, rfl, StdSimplex.map_injective hg ?_⟩
  rw [← h, StdSimplex.map_map]
  rfl

namespace GluingData

variable {S : GluingData.{u}}

variable (S) in
/-- The points of the simplices of gluing data, before gluing. -/
abbrev PrePoint : Type u := Σ n : ℕ, S.Simplex n × StdSimplex ℝ (Fin (n + 1))

/-- Faces along injections with the same image agree. -/
theorem mk_face_eq_of_range_eq {m k n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} {g : ⦋k⦌ ⟶ ⦋n⦌} [Mono f] [Mono g]
    (h : Set.range f.toOrderHom = Set.range g.toOrderHom) (s : S.Simplex n) :
    (⟨m, face f s⟩ : Σ n, S.Simplex n) = ⟨k, face g s⟩ := by
  obtain ⟨i, _, h1⟩ := exists_isIso_of_range_eq h
  obtain rfl : m = k := SimplexCategory.eq_of_isIso i
  obtain rfl := SimplexCategory.eq_id_of_isIso i
  obtain rfl : g = f := (Category.id_comp g).symm.trans h1
  rfl

/-- The interior points `(B_f s, u)` with `f_* u = t` do not depend on `f`. -/
theorem mk_face_eq_of_map_eq {m k n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} {g : ⦋k⦌ ⟶ ⦋n⦌} [Mono f] [Mono g]
    {u : StdSimplex ℝ (Fin (m + 1))} {v : StdSimplex ℝ (Fin (k + 1))} (hu : IsInterior u)
    (hv : IsInterior v) (h : u.map f.toOrderHom = v.map g.toOrderHom) (s : S.Simplex n) :
    (⟨m, face f s, u⟩ : S.PrePoint) = ⟨k, face g s, v⟩ := by
  obtain ⟨i, _, h1, h2⟩ := isInterior_map_unique hu hv h
  obtain rfl : m = k := SimplexCategory.eq_of_isIso i
  obtain rfl := SimplexCategory.eq_id_of_isIso i
  obtain rfl : g = f := (Category.id_comp g).symm.trans h1
  obtain rfl : u = v := (StdSimplex.map_id u).symm.trans h2
  rfl

/-- The interior point to which a point of a simplex is glued. -/
def reduce {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) : S.PrePoint :=
  have := (exists_isInterior_map t).choose_spec.choose_spec.choose
  ⟨_, face (exists_isInterior_map t).choose_spec.choose s,
    (exists_isInterior_map t).choose_spec.choose_spec.choose_spec.choose⟩

theorem reduce_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n)
    {u : StdSimplex ℝ (Fin (m + 1))} (hu : IsInterior u) :
    reduce s (u.map f.toOrderHom) = ⟨m, face f s, u⟩ := by
  have h := exists_isInterior_map (u.map f.toOrderHom)
  have := h.choose_spec.choose_spec.choose
  exact mk_face_eq_of_map_eq h.choose_spec.choose_spec.choose_spec.choose_spec.1 hu
    h.choose_spec.choose_spec.choose_spec.choose_spec.2 s

theorem reduce_of_isInterior {n : ℕ} (s : S.Simplex n) {t : StdSimplex ℝ (Fin (n + 1))}
    (ht : IsInterior t) : reduce s t = ⟨n, s, t⟩ := by
  have h := reduce_map (𝟙 ⦋n⦌) s ht
  rw [face_id] at h
  exact (congrArg (reduce s) (StdSimplex.map_id t).symm).trans h

theorem reduce_face {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n)
    (t : StdSimplex ℝ (Fin (m + 1))) : reduce (face f s) t = reduce s (t.map f.toOrderHom) := by
  obtain ⟨k, g, _, u, hu, rfl⟩ := exists_isInterior_map t
  have : Mono (g ≫ f) := mono_comp g f
  rw [reduce_map g _ hu, ← face_comp, ← reduce_map (g ≫ f) s hu, StdSimplex.map_map]
  rfl

/-- The interior point representing a point of the space of a trisp. -/
def reduceSpace (z : S.Space) : S.PrePoint :=
  spaceDesc (Z := TopCat.trivial.obj S.PrePoint) (fun _ s => ⟨reduce s, continuous_top⟩)
    (fun _ _ f _ s t => reduce_face f s t) z

theorem reduceSpace_point {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    reduceSpace (point s t) = reduce s t :=
  spaceDesc_point (Z := TopCat.trivial.obj S.PrePoint) _ _ s t

/-- Every point of the space of a trisp is an interior point of a simplex. -/
theorem exists_isInterior_point (z : S.Space) :
    ∃ (n : ℕ) (s : S.Simplex n) (t : _), IsInterior t ∧ point s t = z := by
  obtain ⟨n, s, t, rfl⟩ := exists_point z
  obtain ⟨m, f, _, u, hu, rfl⟩ := exists_isInterior_map t
  exact ⟨m, face f s, u, hu, point_face f s u⟩

/-- Interior points of simplices are not identified by the gluing. -/
theorem point_injective_of_isInterior {m n : ℕ} {s : S.Simplex m} {s' : S.Simplex n}
    {t : StdSimplex ℝ (Fin (m + 1))} {t' : StdSimplex ℝ (Fin (n + 1))} (ht : IsInterior t)
    (ht' : IsInterior t') (h : point s t = point s' t') :
    (⟨m, s, t⟩ : S.PrePoint) = ⟨n, s', t'⟩ := by
  rw [← reduce_of_isInterior s ht, ← reduce_of_isInterior s' ht', ← reduceSpace_point, h,
    reduceSpace_point]

/-- **The open simplices partition the space of a trisp**: a point is the same as a simplex and a
point in its interior. -/
def cellEquiv (S : GluingData.{u}) :
    (Σ n : ℕ, S.Simplex n × {t : StdSimplex ℝ (Fin (n + 1)) // IsInterior t}) ≃ S.Space :=
  Equiv.ofBijective (fun p => point p.2.1 p.2.2.1) (by
    constructor
    · rintro ⟨m, s, t, ht⟩ ⟨n, s', t', ht'⟩ h
      have h' := point_injective_of_isInterior ht ht' h
      obtain rfl : m = n := congrArg Sigma.fst h'
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
      rfl
    · intro z
      obtain ⟨n, s, t, ht, rfl⟩ := exists_isInterior_point z
      exact ⟨⟨n, s, t, ht⟩, rfl⟩)

@[simp]
theorem cellEquiv_apply (p : Σ n : ℕ, S.Simplex n × {t : StdSimplex ℝ (Fin (n + 1)) //
    IsInterior t}) : cellEquiv S p = point p.2.1 p.2.2.1 := rfl

/-- In a regular trisp every closed simplex is mapped injectively to the space. -/
theorem IsRegular.injective_point (hS : S.IsRegular) {n : ℕ} (s : S.Simplex n) :
    Function.Injective (point s) := by
  intro t t' h
  obtain ⟨m, f, _, u, hu, rfl⟩ := exists_isInterior_map t
  obtain ⟨k, g, _, v, hv, rfl⟩ := exists_isInterior_map t'
  have h' : (⟨m, face f s, u⟩ : S.PrePoint) = ⟨k, face g s, v⟩ := by
    rw [← reduce_map f s hu, ← reduce_map g s hv, ← reduceSpace_point, h, reduceSpace_point]
  obtain rfl : m = k := congrArg Sigma.fst h'
  obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
  obtain rfl := hS.face_injective h1
  rfl

/-- The vertices of a simplex, as points of the space. -/
theorem point_single {n : ℕ} (s : S.Simplex n) (i : Fin (n + 1)) :
    point s (.single i) = point (vertex s i) (.single 0) := by
  rw [vertex, point_face, StdSimplex.map_single]
  rfl

/-- A trisp is regular exactly when every closed simplex is mapped injectively to the space. -/
theorem isRegular_iff_injective_point :
    S.IsRegular ↔ ∀ (n : ℕ) (s : S.Simplex n), Function.Injective (point s) := by
  refine ⟨fun h n s => h.injective_point s, fun h n s i j hij => ?_⟩
  have h1 := h n s ((point_single s i).trans ((congrArg (point · _) hij).trans
    (point_single s j).symm))
  have h2 := congrArg (fun t : StdSimplex ℝ (Fin (n + 1)) => t.weights j) h1
  by_contra hne
  simp [Finsupp.single_eq_of_ne' hne] at h2

end GluingData

end TopComb
