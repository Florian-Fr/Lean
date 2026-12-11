module

public import TopComb.PLMfd.NbhdCompare
public import TopComb.PLMfd.Derived

@[expose] public section

/-!
# The derived neighbourhood function (the canonical `N`)

For a finite complex `K` and a subcomplex `Z`, `ψ_Z = derivedNbhdFn K hK Z` is simplexwise
linear on the first barycentric derived `K′`: `0` at the barycentres of the faces of `Z`, and `1`
at the others. It is the total derived weight off `Z` (`RegNbhd.repOf`). Its sublevel sets are
the derived neighbourhoods `N_ε(Z; K′) = derivedNbhd K hK Z ε`.

`TopComb.isNbhdFn_derivedNbhdFn`: `ψ_Z` is a neighbourhood function of `|Z|` in `|K|` (`IsNbhdFn`:
PL, nonnegative, zero exactly on `|Z|`). `Z` need not be full in `K`. This makes `N(Z; K′)` one
admissible choice in the statements of `TopComb.Unknot.Expansion`, which hold for every
neighbourhood function. By the sublevel comparison (`eventually_exists_sublevel_plEquiv_rel`), all
choices agree rel any finite family of subpolyhedra; so C3 and C4 may use any of them.
-/

noncomputable section

open Set Geometry Filter Topology TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ψ` is a **neighbourhood function** of `X` in `P`: PL on `P`, nonnegative, zero exactly on
`X`. -/
def IsNbhdFn (P X : Set E) (ψ : E → ℝ) : Prop :=
  TauCeti.IsPLOn ψ P ∧ (∀ x ∈ P, 0 ≤ ψ x) ∧ ∀ x ∈ P, ψ x = 0 ↔ x ∈ X

variable [DecidableEq E]

/-- The derived point of a face: its barycentre. -/
def derivedPt (s : Finset E) : E := s.centroid ℝ id

open Classical in
/-- `ψ_Z`: the total weight, in the first derived `K′`, on the barycentres of the faces of `K`
that are not faces of `Z`. -/
def derivedNbhdFn (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (Z : SimplicialComplex ℝ E) (x : E) : ℝ :=
  ∑ s ∈ hK.toFinset.filter (fun s => s ∉ Z.faces), repOf hK.toFinset derivedPt x s

/-- **The derived neighbourhood** `N_ε(Z; K′) = {x ∈ |K| | ψ_Z x ≤ ε}`. -/
def derivedNbhd (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (Z : SimplicialComplex ℝ E)
    (ε : ℝ) : Set E :=
  {x ∈ K.space | derivedNbhdFn K hK Z x ≤ ε}

omit [DecidableEq E] in
theorem derivedPt_mem {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces) :
    derivedPt s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
  centroid_mem_intrinsicInterior hs

/-- A weighted sum of derived coordinates is PL on `|K|`. -/
theorem isPiecewiseAffineOn_sum_repOf [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {Fs : Finset (Finset E)} {b : Finset E → E} (hFs : ∀ s ∈ Fs, s ∈ K.faces)
    (hFs' : ∀ s ∈ K.faces, s ∈ Fs)
    (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (c : Finset E → ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun x => ∑ s ∈ Fs, c s * repOf Fs b x s) K.space := by
  have hmem : ∀ c ∈ chains Fs, c ⊆ Fs ∧ ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s := fun c hc =>
    ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2⟩
  have hind : ∀ c : chains Fs, AffineIndependent ℝ (fun u : (c : Finset (Finset E)) => b u) :=
    fun c => affineIndependent_chain hFs hb (hmem c c.2).1 (hmem c c.2).2
  choose f hf using fun c : chains Fs => (hind c).exists_continuousAffineMap_apply_affineCombination
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := chains Fs)
    (C := fun c => convexHull ℝ (range fun u : (c : Finset (Finset E)) => b u))
    (A := fun c' => ∑ u : (c' : Finset (Finset E)), c u • f c' u)
    (fun c => (hind c).range.isConvexPolyhedron_convexHull) ?_ ?_
  · intro x hx
    have h := isRep_repOf hFs' hb hx
    set w := repOf Fs b x
    set c := Fs.filter fun s => w s ≠ 0
    have hc : c ∈ chains Fs := Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.filter_subset _ _),
      fun s hs t ht => h.chain s t (Finset.mem_filter.1 hs).2 (Finset.mem_filter.1 ht).2⟩
    refine mem_iUnion.2 ⟨⟨c, hc⟩, ?_⟩
    rw [← h.sum_smul_filter, ← Finset.sum_coe_sort c (fun u => w u • b u)]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h.nonneg i) ?_ fun i _ =>
      subset_convexHull ℝ _ (mem_range_self i)
    rw [Finset.sum_coe_sort c w]
    exact h.sum_filter
  · rintro ⟨c', hc⟩ x ⟨hx, hxc⟩
    obtain ⟨hcF, hch⟩ := hmem c' hc
    rw [convexHull_range_eq_exists_affineCombination] at hxc
    obtain ⟨T, μ, hμ0, hμ1, rfl⟩ := hxc
    set μ' : c' → ℝ := Set.indicator (T : Set c') μ
    have hμ'1 : ∑ i, μ' i = 1 := by
      rw [← hμ1, Finset.sum_indicator_subset _ (Finset.subset_univ T)]
    have hμ'0 : ∀ i, 0 ≤ μ' i := fun i => by
      simp only [μ', Set.indicator]
      split_ifs with h
      · exact hμ0 i h
      · exact le_rfl
    rw [Finset.affineCombination_indicator_subset _ _ (Finset.subset_univ T)]
    set W : Finset E → ℝ := fun u => if h : u ∈ c' then μ' ⟨u, h⟩ else 0
    have hW : IsRep Fs b (Finset.univ.affineCombination ℝ (fun u : c' => b u) μ') W := by
      refine ⟨fun u hu => hcF ?_, fun u => ?_, fun u t hu ht => ?_, ?_, ?_⟩
      · by_contra hn
        exact hu (dite_eq_right hn)
      · simp only [W]
        split_ifs
        · exact hμ'0 _
        · exact le_rfl
      · have hu' : u ∈ c' := by by_contra hn; exact hu (dite_eq_right hn)
        have ht' : t ∈ c' := by by_contra hn; exact ht (dite_eq_right hn)
        exact hch u hu' t ht'
      · rw [sum_dite_eq hcF μ', hμ'1]
      · have := sum_dite_eq hcF (fun i => μ' i • b i)
        simp only [W]
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ'1, ← this]
        exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    have hrep := repOf_eq hFs hb hW
    have hcoord : ∀ i, f ⟨c', hc⟩ i (Finset.univ.affineCombination ℝ (fun u : c' => b u) μ') =
        μ' i := (hf ⟨c', hc⟩).1 μ' hμ'1
    show ∑ s ∈ Fs, c s * repOf Fs b _ s = _
    rw [hrep]
    have happ : (∑ u : (c' : Finset (Finset E)), c u • f ⟨c', hc⟩ u)
        (Finset.univ.affineCombination ℝ (fun u : c' => b u) μ') = ∑ u : c', c u * μ' u := by
      have hsum : ∀ (A : c' → E →ᴬ[ℝ] ℝ) (y : E), (∑ i, A i) y = ∑ i, A i y := fun A y =>
        map_sum (AddMonoidHom.mk' (fun A : E →ᴬ[ℝ] ℝ => A y) (fun _ _ => rfl)) A _
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousAffineMap.smul_apply, hcoord i, smul_eq_mul]
    rw [happ, ← sum_dite_eq hcF (fun i => c i * μ' i)]
    exact Finset.sum_congr rfl fun u _ => by simp only [W]; split_ifs <;> simp

/-- **The derived neighbourhood function is a neighbourhood function** of `|Z|` in `|K|`. -/
theorem isNbhdFn_derivedNbhdFn [FiniteDimensional ℝ E] {K Z : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hZK : Z ≤ K) :
    IsNbhdFn K.space Z.space (derivedNbhdFn K hK Z) := by
  classical
  set Fs := hK.toFinset
  have hFs : ∀ s ∈ Fs, s ∈ K.faces := fun s hs => hK.mem_toFinset.1 hs
  have hFs' : ∀ s ∈ K.faces, s ∈ Fs := fun s hs => hK.mem_toFinset.2 hs
  have hb : ∀ s ∈ K.faces, derivedPt s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => derivedPt_mem hs
  have hfun : derivedNbhdFn K hK Z =
      fun x => ∑ s ∈ Fs, (if s ∈ Z.faces then 0 else 1) * repOf Fs derivedPt x s := by
    funext x
    rw [derivedNbhdFn, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases hs : s ∈ Z.faces <;> simp [hs, Fs]
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hfun]
    exact (isPiecewiseAffineOn_sum_repOf hFs hFs' hb _).isPLOn
  · exact Finset.sum_nonneg fun s _ => (isRep_repOf hFs' hb hx).nonneg s
  · have h := isRep_repOf hFs' hb hx
    obtain ⟨s₀, hs₀, htop⟩ := h.exists_top
    have hxs := h.mem_intrinsicInterior hFs hb hs₀ htop
    have hs₀K := hFs s₀ (h.supp s₀ hs₀)
    rw [derivedNbhdFn, Finset.sum_eq_zero_iff_of_nonneg fun s _ => h.nonneg s]
    constructor
    · intro h0
      have hs₀Z : s₀ ∈ Z.faces := by
        by_contra hn
        exact hs₀ (h0 s₀ (Finset.mem_filter.2 ⟨hFs' s₀ hs₀K, hn⟩))
      exact Z.convexHull_subset_space hs₀Z (intrinsicInterior_subset hxs)
    · intro hxZ s hs
      obtain ⟨-, hsZ⟩ := Finset.mem_filter.1 hs
      by_contra hne
      have hs₀Z : s₀ ∈ Z.faces := by
        by_contra hn
        exact Set.disjoint_left.1
          (SimplicialComplex.disjoint_intrinsicInterior_space_of_not_mem hZK hs₀K hn) hxs hxZ
      exact hsZ (Z.down_closed hs₀Z (htop s hne)
        (K.nonempty_of_mem_faces (hFs s (h.supp s hne))))

end TopComb
