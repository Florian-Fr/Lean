module

public import TopComb.EquivariantHomotopy.TorusRep.CellBounds
public import TopComb.EquivariantHomotopy.TorusRep.CellExtension
public import TopComb.EquivariantHomotopy.TorusRep.JoinMaps
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinSpheres

/-!
# Equivariant maps between homotopy representations of a torus

Let `X` be a homotopy representation of a torus `T` with the dimension function `d`, and let `S` be
the unit sphere of a sum of nontrivial characters `χ₁, …, χ_m`. Let `Z` be a `T`-space such that the
fixed set of `L` is a homotopy sphere of the same dimension as the fixed set of `L` in `X * S`. Then
every map `X^T → Z^T` extends to a `T`-map `X * S → Z`, and two `T`-maps `X * S → Z` are
`T`-homotopic if their restrictions `X^T → Z^T` are homotopic. For finite groups the degrees of the
maps on the fixed sets enter here; for a torus the orbits `T/K`, `K ≠ T`, have positive dimension
and the obstruction groups vanish (T. tom Dieck, *Transformation Groups*, II.4, II.10, and
III (5.16)).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped unitInterval

namespace TopComb.TorusRep

universe u v

variable {T : Type v} {X : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CompactSpace T] [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] [T2Space X]
  {Z : Type*} [TopologicalSpace Z] [MulAction T Z] [ContinuousSMul T Z] {m k : ℕ}
  {χ : Fin m → T →ₜ* Circle} {d dZ : Subgroup T → ℕ}

/-- The point `0` of the polydisc. -/
def origin (χ : Fin m → T →ₜ* Circle) : Poly χ := fun _ => zero

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem smul_origin (g : T) : g • origin χ = origin χ := funext fun _ => rot_zero _

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem count_top (hχ : ∀ i, Function.Surjective (χ i)) : count χ ⊤ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ?_
  obtain ⟨g, hg⟩ := hχ i (Circle.exp Real.pi)
  have h1 : χ i g = 1 := h (Subgroup.mem_top g)
  have h2 : (Circle.exp Real.pi : ℂ) = 1 := by rw [← hg, h1]; rfl
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The set on which a homotopy of maps of `P × X` is prescribed: the ends, the points with
`|w| = 1` and the fixed points. -/
def homotopyBase (χ : Fin m → T →ₜ* Circle) (X : Type*) [MulAction T X] :
    Set ((Triv I × Poly χ) × X) :=
  {p | (p.1.1 = (0 : I) ∨ p.1.1 = (1 : I) ∨ ∃ i, size p.1.2 i = 1) ∨
    p.1.2 = origin χ ∧ ∀ g : T, g • p.2 = p.2}

/-- The set on which a map of `P × X` is prescribed. -/
def mapBase (χ : Fin m → T →ₜ* Circle) (X : Type*) [MulAction T X] : Set (Poly χ × X) :=
  {p | (∃ i, size p.1 i = 1) ∨ p.1 = origin χ ∧ ∀ g : T, g • p.2 = p.2}

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem isClosed_stationary : IsClosed {x : X | ∀ g : T, g • x = x} := by
  have h : {x : X | ∀ g : T, g • x = x} = ⋂ g : T, {x | g • x = x} := by ext; simp
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem isClosed_mapBase : IsClosed (mapBase χ X) := by
  have h₁ : IsClosed {p : Poly χ × X | ∃ i, size p.1 i = 1} :=
    (isClosed_polySphere χ).preimage continuous_fst
  have h₂ : IsClosed {p : Poly χ × X | p.1 = origin χ} :=
    isClosed_singleton.preimage continuous_fst
  exact h₁.union (h₂.inter (isClosed_stationary.preimage continuous_snd))

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem isClosed_homotopyBase : IsClosed (homotopyBase χ X) := by
  have h₀ : IsClosed {p : (Triv I × Poly χ) × X | p.1.1 = (0 : I)} :=
    isClosed_singleton.preimage (continuous_fst.comp continuous_fst)
  have h₁ : IsClosed {p : (Triv I × Poly χ) × X | p.1.1 = (1 : I)} :=
    isClosed_singleton.preimage (continuous_fst.comp continuous_fst)
  have h₂ : IsClosed {p : (Triv I × Poly χ) × X | (p.1.2, p.2) ∈ mapBase χ X} :=
    isClosed_mapBase.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h : homotopyBase χ X = {p | p.1.1 = (0 : I)} ∪ ({p | p.1.1 = (1 : I)} ∪
      {p | (p.1.2, p.2) ∈ mapBase χ X}) := by
    ext p
    change ((_ ∨ _ ∨ _) ∨ _) ↔ (_ ∨ _ ∨ _ ∨ _)
    rw [or_assoc, or_assoc]
    exact Iff.rfl
  rw [h]
  exact h₀.union (h₁.union h₂)

omit [TopologicalSpace X] [ContinuousSMul T X] [T2Space X] [IsTopologicalGroup T]
  [CompactSpace T] in
theorem smul_mem_mapBase (g : T) (p : Poly χ × X) (hp : p ∈ mapBase χ X) :
    g • p ∈ mapBase χ X := by
  rcases hp with hp | ⟨hp, hp'⟩
  · exact .inl (hp.imp fun i hi => (size_smul g _ i).trans hi)
  · refine .inr ⟨(congrArg (g • ·) hp).trans (smul_origin g), fun h => ?_⟩
    change h • g • p.2 = g • p.2
    rw [hp' g, hp' h]

omit [TopologicalSpace X] [ContinuousSMul T X] [T2Space X] [IsTopologicalGroup T]
  [CompactSpace T] in
theorem smul_mem_homotopyBase (g : T) (p : (Triv I × Poly χ) × X) (hp : p ∈ homotopyBase χ X) :
    g • p ∈ homotopyBase χ X := by
  rcases hp with (hp | hp | hp) | hp
  · exact .inl (.inl hp)
  · exact .inl (.inr (.inl hp))
  · rcases smul_mem_mapBase g (p.1.2, p.2) (.inl hp) with h | h
    · exact .inl (.inr (.inr h))
    · exact .inr h
  · rcases smul_mem_mapBase g (p.1.2, p.2) (.inr hp) with h | h
    · exact .inl (.inr (.inr h))
    · exact .inr h

/-- A factor of the cube as the parameter of a homotopy. -/
def cellHomeomorph (n : ℕ) (χ : Fin m → T →ₜ* Circle) :
    Triv (CubeDisk (n + 1)) × Poly χ ≃ₜ Triv (CubeDisk n) × (Triv I × Poly χ) where
  toFun p := ((cubeSuccHomeomorph n p.1).2, ((cubeSuccHomeomorph n p.1).1, p.2))
  invFun p := ((cubeSuccHomeomorph n).symm (p.2.1, p.1), p.2.2)
  left_inv p := Prod.ext ((cubeSuccHomeomorph n).symm_apply_apply p.1) rfl
  right_inv p := by
    have h := (cubeSuccHomeomorph n).apply_symm_apply (p.2.1, p.1)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₂ (Prod.ext h₁ rfl)
  continuous_toFun := by
    have h := (cubeSuccHomeomorph n).continuous.comp
      (continuous_fst (X := CubeDisk (n + 1)) (Y := Poly χ))
    exact (continuous_snd.comp h).prodMk ((continuous_fst.comp h).prodMk continuous_snd)
  continuous_invFun := ((cubeSuccHomeomorph n).symm.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd)

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem cellHomeomorph_boundary (n : ℕ) (p : Triv (CubeDisk (n + 1)) × Poly χ) :
    p.1 ∈ CubeDisk.boundary (n + 1) ↔ (cellHomeomorph n χ p).2.1 = (0 : I) ∨
      (cellHomeomorph n χ p).2.1 = (1 : I) ∨
        (cellHomeomorph n χ p).1 ∈ CubeDisk.boundary n :=
  (cubeSuccHomeomorph_mem_iff p.1).symm

section Cells

variable {D : Set X} (K : RelGCWComplex T (univ : Set X) D)

omit [IsTopologicalGroup T] [CompactSpace T] [ContinuousSMul T X] [T2Space X] in
/-- The preimage of the fixed points under the map of a cell. -/
theorem stationary_iff (n : ℕ) (j : K.cell n) (u : CubeDisk n) (hu : u ∉ CubeDisk.boundary n) :
    (∀ g : T, g • K.charMap n j u = K.charMap n j u) ↔ K.isotropy n j = ⊤ := by
  have hu' : ‖(u : Fin n → ℝ)‖ < 1 := (CubeDisk.norm_lt_one_or_eq_one u).resolve_right hu
  constructor
  · intro h
    refine eq_top_iff.mpr fun g _ => ?_
    have h1 : (1 : T) • K.charMap n j u = g • K.charMap n j u := by rw [one_smul, h g]
    have h2 := ((K.cells n).injective hu' hu' h1).2.2
    rwa [inv_one, one_mul] at h2
  · intro h g
    exact (K.cells n).smul_charMap j g (by
      change g ∈ K.isotropy n j
      rw [h]; trivial) u

variable (e : T ≃ₜ* (Fin k → Circle)) (hχ : ∀ i, Function.Surjective (χ i))
  (hd : ∀ H : Subgroup T, IsClosed (H : Set T) →
    HomotopySphere.HasExpectedDimension (fixedPoints H X) (d H))
  (hZ : HomotopyRep.HasDimensions Z dZ)
  (hdZ : ∀ L : Subgroup T, IsClosed (L : Set T) → dZ L = d L + 2 * count χ L)

include e hχ hd hZ hdZ

omit [IsTopologicalGroup T] in
/-- The extension problems for a cell of `X`. The additional number `r ≤ 1` is the dimension of the
parameter space. -/
theorem extends_cell (n : ℕ) (j : K.cell n) {r : ℕ} (hr : r ≤ 1) :
    (K.isotropy n j ≠ ⊤ → Extends (K.isotropy n j) (Triv (CubeDisk (n + r)) × Poly χ)
      (polyBoundary (n + r) χ) Z) ∧
    (K.isotropy n j = ⊤ → Extends (K.isotropy n j) (Triv (CubeDisk (n + r)) × Poly χ)
      (puncturedBoundary (n + r) χ) Z) := by
  have hc := (K.cells n).isClosed_isotropy j
  constructor
  · intro hj
    refine extends_polydisc χ (n + r) hc fun L hL hLH p hp => ?_
    refine diskExtension_of_hasIndex (hZ L hL) ?_
    have h1 := cell_succ_lt K e hd n j hj
    have h2 := dimension_antitone hd hc hL hLH
    have h3 := hdZ L hL
    change n + 1 < d ((K.cells n).isotropy j) at h1
    omega
  · intro hj
    refine extends_punctured χ (n + r) hc fun L hL hLH _ p _ hps => ?_
    refine diskExtension_of_hasIndex (hZ L hL) ?_
    have h1 := cell_lt K hd n j
    have h2 := dimension_antitone hd hc hL hLH
    have h3 := hdZ L hL
    have h4 := hps fun i c => by
      obtain ⟨g, hg⟩ := hχ i c
      refine ⟨g, ?_, hg⟩
      rw [hj]; trivial
    change n < d ((K.cells n).isotropy j) at h1
    omega

include K

/-- **Existence of maps on `P × X`.** -/
theorem exists_extend_map (hD : D = ∅) (f : Poly χ × X → Z) (hf : ContinuousOn f (mapBase χ X))
    (hfG : ∀ (g : T), ∀ p ∈ mapBase χ X, f (g • p) = g • f p) :
    ∃ F : C(Poly χ × X, Z), (∀ (g : T) p, F (g • p) = g • F p) ∧ ∀ p ∈ mapBase χ X, F p = f p := by
  refine K.exists_extend_equivariant isClosed_mapBase smul_mem_mapBase
    (by rw [hD]; exact fun _ _ h => h.elim) hf hfG fun n j => ?_
  obtain ⟨h₁, h₂⟩ := extends_cell K e hχ hd hZ hdZ n j (r := 0) zero_le_one
  by_cases hj : K.isotropy n j = ⊤
  · refine (h₂ hj).congr_set (Set.ext fun p => ?_)
    change (p.1 ∈ CubeDisk.boundary n ∨ (∃ i, size p.2 i = 1) ∨ _ ∧ _) ↔ (_ ∨ _) ∨ ∀ i, _
    rw [← or_assoc]
    by_cases hu : p.1 ∈ CubeDisk.boundary n
    · exact iff_of_true (.inl (.inl hu)) (.inl (.inl hu))
    · exact or_congr Iff.rfl ⟨fun h => congrFun h.1, fun h => ⟨funext h,
        (stationary_iff K n j p.1 hu).mpr hj⟩⟩
  · refine (h₁ hj).congr_set (Set.ext fun p => ?_)
    change (p.1 ∈ CubeDisk.boundary n ∨ (∃ i, size p.2 i = 1) ∨ _ ∧ _) ↔ (_ ∨ _)
    rw [← or_assoc]
    by_cases hu : p.1 ∈ CubeDisk.boundary n
    · exact iff_of_true (.inl (.inl hu)) (.inl hu)
    · exact or_iff_left fun h => hj ((stationary_iff K n j p.1 hu).mp h.2)

/-- **Existence of homotopies on `P × X`.** -/
theorem exists_extend_homotopy (hD : D = ∅) (f : (Triv I × Poly χ) × X → Z)
    (hf : ContinuousOn f (homotopyBase χ X))
    (hfG : ∀ (g : T), ∀ p ∈ homotopyBase χ X, f (g • p) = g • f p) :
    ∃ F : C((Triv I × Poly χ) × X, Z), (∀ (g : T) p, F (g • p) = g • F p) ∧
      ∀ p ∈ homotopyBase χ X, F p = f p := by
  refine K.exists_extend_equivariant isClosed_homotopyBase smul_mem_homotopyBase
    (by rw [hD]; exact fun _ _ h => h.elim) hf hfG fun n j => ?_
  obtain ⟨h₁, h₂⟩ := extends_cell K e hχ hd hZ hdZ n j (r := 1) le_rfl
  let c := cellHomeomorph n χ
  have hb := cellHomeomorph_boundary (χ := χ) n
  have key (p : Triv (CubeDisk (n + 1)) × Poly χ) :
      c p ∈ cellProblem (homotopyBase χ X) (K.charMap n j) ↔ p ∈ polyBoundary (n + 1) χ ∨
        p.2 = origin χ ∧ ∀ g : T, g • K.charMap n j (c p).1 = K.charMap n j (c p).1 := by
    change ((c p).1 ∈ CubeDisk.boundary n ∨ ((c p).2.1 = (0 : I) ∨ (c p).2.1 = (1 : I) ∨
      ∃ i, size p.2 i = 1) ∨ _) ↔ (p.1 ∈ CubeDisk.boundary (n + 1) ∨ ∃ i, size p.2 i = 1) ∨ _
    rw [hb p]
    tauto
  by_cases hj : K.isotropy n j = ⊤
  · refine (h₂ hj).congr c (fun g p => rfl) fun p => (key p).trans ?_
    change _ ↔ _ ∨ ∀ i, _
    by_cases hu : (c p).1 ∈ CubeDisk.boundary n
    · exact iff_of_true (.inl (.inl ((hb p).mpr (.inr (.inr hu)))))
        (.inl (.inl ((hb p).mpr (.inr (.inr hu)))))
    · exact or_congr Iff.rfl ⟨fun h => congrFun h.1, fun h => ⟨funext h,
        (stationary_iff K n j _ hu).mpr hj⟩⟩
  · refine (h₁ hj).congr c (fun g p => rfl) fun p => (key p).trans ?_
    by_cases hu : (c p).1 ∈ CubeDisk.boundary n
    · exact iff_of_true (.inl (.inl ((hb p).mpr (.inr (.inr hu)))))
        (.inl ((hb p).mpr (.inr (.inr hu))))
    · exact or_iff_left fun h => hj ((stationary_iff K n j _ hu).mp h.2)

end Cells

end TopComb.TorusRep
