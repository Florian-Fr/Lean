module

public import TopComb.Index.Spaces
public import TopComb.Index.JoinMaps
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# The index of a product with a sphere

For a `C₂`-space `X` of finite index `ind X = m` and the antipodal sphere `Sⁿ`, the product has
index `ind (X × Sⁿ) = min m n` (`ind_prod_sphere`). The proof extends maps over round join
coordinates; the product of the
join quotient with the identity of an arbitrary space is proper, hence a quotient map.
-/

@[expose] public section

noncomputable section
open Set Topology
open TopComb Examples

namespace TopComb.Hedetniemi.Endgame

-- Convert the mapping-index predicate to an actual equivariant sphere map.
theorem exists_sphereMap {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    {d : ℕ} (h : Z2.IndexLE X d) :
    Nonempty (EquivariantMap ℤˣ X (Sphere d)) := by
  obtain ⟨f, hn, hf⟩ := h
  let f' : C(X, Sphere d) :=
      ⟨fun x => ⟨f x, by simpa using hn x⟩, f.continuous.subtype_mk (fun x => by simpa using hn x)⟩
  refine ⟨⟨f', ?_⟩⟩
  intro g x
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · change f' ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • f' x
    rw [TauCeti.Sphere.neg_one_smul]
    apply Subtype.ext
    change f ((-1 : ℤˣ) • x) = -f x
    exact hf x

/-- Pair two equivariant maps with common domain. -/
def pairMap {X Y W : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    [TopologicalSpace Y] [MulAction ℤˣ Y] [TopologicalSpace W] [MulAction ℤˣ W]
    (f : EquivariantMap ℤˣ X Y) (g : EquivariantMap ℤˣ X W) :
    EquivariantMap ℤˣ X (Y × W) :=
  ⟨f.toContinuousMap.prodMk g.toContinuousMap,
    fun u x => Prod.ext (f.map_smul' u x) (g.map_smul' u x)⟩

/-- Product of two equivariant maps. -/
def prodMap {X Y W V : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    [TopologicalSpace Y] [MulAction ℤˣ Y] [TopologicalSpace W] [MulAction ℤˣ W]
    [TopologicalSpace V] [MulAction ℤˣ V]
    (f : EquivariantMap ℤˣ X Y) (g : EquivariantMap ℤˣ W V) :
    EquivariantMap ℤˣ (X × W) (Y × V) :=
  pairMap (f.comp Z2.fstMap) (g.comp Z2.sndMap)

set_option maxHeartbeats 1000000 in
/-- A join-coordinate extension of a map from the smaller sphere product.
This is the core of DKV Theorem 3.4. -/
theorem indexLE_pad {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    {n k : ℕ} (h : Z2.IndexLE (X × Sphere n) k) (b : ℕ) :
    Z2.IndexLE (X × Sphere (n + b + 1)) (k + b + 1) := by
  obtain ⟨f⟩ := exists_sphereMap h
  let P := X × SphereJoin.Domain n b
  let π : C(P, X × Sphere (n+b+1)) :=
    ⟨Prod.map id SphereJoin.map, continuous_id.prodMap (SphereJoin.continuous_map n b)⟩
  have hproper : IsProperMap π :=
    isProperMap_id.prodMap ((SphereJoin.continuous_map n b).isProperMap)
  have hπ : IsQuotientMap π := hproper.isClosedMap.isQuotientMap π.continuous
    (Function.Surjective.prodMap Function.surjective_id (SphereJoin.map_surjective n b))
  let F : C(P, Sphere (k+b+1)) :=
    ⟨fun p => SphereJoin.map (f (p.1, p.2.1), p.2.2.1, p.2.2.2), 
      (SphereJoin.continuous_map k b).comp
      ((f.toContinuousMap.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk continuous_snd.snd)⟩
  have fibers : Function.FactorsThrough F π := by
    rintro ⟨x,p⟩ ⟨y,q⟩ hpq
    have hxy : x = y := congrArg Prod.fst hpq
    subst y
    obtain ⟨ht, ha, hb⟩ := SphereJoin.parameters_of_eq (congrArg Prod.snd hpq)
    have he : p.2.2 = q.2.2 := Subtype.ext ht
    change SphereJoin.map (f (x,p.1),p.2.1,p.2.2) =
      SphereJoin.map (f (x,q.1),q.2.1,q.2.2)
    rw [← he]
    rcases eq_or_lt_of_le p.2.2.property.1 with hz | hpos
    · rw [ha (by linarith)]
      exact SphereJoin.map_zero _ _ _ _ hz.symm
    rcases lt_or_eq_of_le p.2.2.property.2 with hlt | hone
    · rw [ha hlt, hb hpos]
    · rw [hb hpos]
      exact SphereJoin.map_one _ _ _ _ hone
  let g := hπ.lift F fibers
  have hg (p : P) : g (π p) = F p :=
    DFunLike.congr_fun (hπ.lift_comp F fibers) p
  refine ⟨⟨fun x => (g x).val, continuous_subtype_val.comp g.continuous⟩,
    fun x => by
      change ‖(g x).val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using (g x).property, ?_⟩
  intro x
  obtain ⟨p, rfl⟩ := hπ.surjective x
  let q : P := ((-1 : ℤˣ) • p.1, SphereJoin.flip p.2)
  have hpq : π q = (-1 : ℤˣ) • π p := by
    apply Prod.ext
    · rfl
    · change SphereJoin.map (SphereJoin.flip p.2) = (-1 : ℤˣ) • SphereJoin.map p.2
      rw [SphereJoin.map_flip, TauCeti.Sphere.neg_one_smul]
  have hF : F q = -F p := by
    change SphereJoin.map (f ((-1 : ℤˣ) • p.1, -p.2.1), -p.2.2.1, p.2.2.2) =
      -SphereJoin.map (f (p.1,p.2.1),p.2.2.1,p.2.2.2)
    have hf' := f.map_smul' (-1 : ℤˣ) (p.1,p.2.1)
    rw [TauCeti.Sphere.neg_one_smul] at hf'
    change f ((-1 : ℤˣ) • p.1, (-1 : ℤˣ) • p.2.1) = -f (p.1,p.2.1) at hf'
    rw [TauCeti.Sphere.neg_one_smul] at hf'
    rw [hf']
    exact SphereJoin.map_flip (f (p.1,p.2.1),p.2.2.1,p.2.2.2)
  change (g ((-1 : ℤˣ) • π p)).val = -(g (π p)).val
  rw [← hpq, hg, hg, hF]
  rfl

/-- DKV Theorem 3.4 for the integer-units action of `C₂`, with a finite
mapping-index value. No compactness or CW hypothesis on `X` is needed. -/
theorem ind_prod_sphere {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    {m : ℕ} (hm : Z2.ind X = m) (n : ℕ) :
    Z2.ind (X × Sphere n) = min m n := by
  have hm' : Z2.IndexLE X m := Z2.ind_le_iff.mp hm.le
  have hnon : Nonempty X := (Z2.natCast_le_ind_iff.mp hm.ge).1
  let := hnon
  let := sphere_nonempty n
  apply le_antisymm
  · rcases le_total m n with h | h
    · rw [min_eq_left h, ← hm]
      exact Z2.ind_le_of_equivariantMap Z2.fstMap
    · rw [min_eq_right h, ← Z2.ind_sphere n]
      exact Z2.ind_le_of_equivariantMap Z2.sndMap
  · apply Z2.natCast_le_ind_iff.mpr
    refine ⟨inferInstance, ?_⟩
    intro k hk h
    obtain ⟨f⟩ := exists_sphereMap hm'
    by_cases hmn : m ≤ n
    · obtain ⟨v⟩ := exists_sphereMap (hm'.mono hmn)
      have hc := h.pullback (pairMap (EquivariantMap.id ℤˣ X) v)
      have := Z2.ind_le_iff.mpr hc
      rw [hm] at this
      have hmk : m ≤ k := Nat.cast_le.mp this
      omega
    · have he : n + (m - n - 1) + 1 = m := by omega
      have hd : Z2.IndexLE (X × Sphere m) (k + (m-n-1) + 1) := by
        have hp := indexLE_pad h (m-n-1)
        rw [he] at hp
        exact hp
      have hc := hd.pullback (pairMap (EquivariantMap.id ℤˣ X) f)
      have := Z2.ind_le_iff.mpr hc
      rw [hm] at this
      have hmk : m ≤ k + (m-n-1) + 1 := Nat.cast_le.mp this
      omega

/-- A sphere map into a free space gives an ordinary equivariant witness. -/
theorem exists_map_of_coindexGE {Y : Type*} [TopologicalSpace Y] [MulAction ℤˣ Y]
    {n : ℕ} (h : Z2.CoindexGE Y n) : Nonempty (EquivariantMap ℤˣ (Sphere n) Y) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨⟨f, ?_⟩⟩
  intro g x
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · change f ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • f x
    rw [TauCeti.Sphere.neg_one_smul]
    exact hf x

/-- An index lower bound and a finite index upper bound can be truncated
to an exact value, by taking the product with the antipodal sphere. -/
theorem ind_truncate {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    {M m : ℕ} (hm : Z2.ind X = m) (hM : (M : WithBot ℕ∞) ≤ Z2.ind X) :
    Z2.ind (X × Sphere M) = M := by
  have hMm : M ≤ m := Nat.cast_le.mp (hm ▸ hM)
  rw [ind_prod_sphere hm, min_eq_right hMm]

/-- Exact indices of the products: from lower and upper index bounds for two spaces and an upper
bound for their product, the indices of the factors and of the product are determined. -/
theorem exact_index_products {X₀ Y₀ : Type*} [TopologicalSpace X₀] [MulAction ℤˣ X₀]
    [TopologicalSpace Y₀] [MulAction ℤˣ Y₀]
    {M n mx my : ℕ} (hn : n ≤ M)
    (hxfin : Z2.ind X₀ = mx) (hyfin : Z2.ind Y₀ = my)
    (hx : (M : WithBot ℕ∞) ≤ Z2.ind X₀) (hy : (M : WithBot ℕ∞) ≤ Z2.ind Y₀)
    (hysphere : Z2.CoindexGE Y₀ n) (hprod : Z2.IndexLE (X₀ × Y₀) n) :
    Z2.ind (X₀ × Sphere M) = M ∧ Z2.ind (Y₀ × Sphere M) = M ∧
      Z2.ind ((X₀ × Sphere M) × (Y₀ × Sphere M)) = n := by
  have hX := ind_truncate hxfin hx
  have hY := ind_truncate hyfin hy
  refine ⟨hX, hY, le_antisymm ?_ ?_⟩
  · exact Z2.ind_le_iff.mpr (hprod.pullback (prodMap Z2.fstMap Z2.fstMap))
  · obtain ⟨f⟩ := exists_map_of_coindexGE
      (hysphere.prod ((Z2.coindexGE_sphere M).mono hn))
    have hle := Z2.ind_le_of_equivariantMap
      (prodMap (EquivariantMap.id ℤˣ (X₀ × Sphere M)) f)
    rw [ind_prod_sphere hX, min_eq_right hn] at hle
    exact hle

end TopComb.Hedetniemi.Endgame
