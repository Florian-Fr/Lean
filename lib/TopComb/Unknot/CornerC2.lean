module

public import TopComb.Unknot.CornerCore
public import TopComb.Unknot.SublevelStep
public import TopComb.PLMfd.NbhdCompareFix
public import TopComb.Unknot.Dominate

@[expose] public section

/-!
# S0: supported C2 for one corner prism collapse

`supportedC2Stmt` proves `SupportedC2Stmt`. Given a corner prism `C = φ(prism a b)` in the interior
of `P`, a neighbourhood `W` of `C` and a neighbourhood function `ψ'` of `Y`, the function
`ψ = min ψ' (M κ_C)` is a neighbourhood function of `X = Y ∪ C` equal to `ψ'` off `W`. Its small
sublevel sets are PL homeomorphic to those of `ψ'` by a map that is the identity off `W`. That
map is the composite of
1. an S1 swap `ψ ⇝ min (min ψ' (κ_F' / 8L)) κ_C`,
2. the corner core (`eventually_plEquiv_core_corner`), the identity off `U = int W ∩ int P`,
3. an S1 swap `min ψ' (κ_F' / 8L) ⇝ ψ'`.

The S1 swaps are the identity on the compact polyhedron `Q = {ψ' ≤ δ, κ_C ≥ c}`, where all four
functions agree with `ψ'`. Every point of a small sublevel set that lies off `W` is in `Q`.
-/

noncomputable section

open Set TauCeti Module Filter Topology

namespace TopComb

/-- **S0 with a pair clause: supported C2 for one corner prism collapse inside `int P`**,
preserving the common zero set of finitely many affine functionals `g` vanishing on the prism. -/
theorem supportedC2_corner_pair {m : ℕ} {P X Y : Set (Fin m → ℝ)} {k : ℕ}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] (Fin m → ℝ)} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    {i₀ : Fin (k + 1)} (hP : IsCompactPolyhedron P) (hc : IsPrismCollapse X Y k φ a b)
    (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) (hCint : φ '' prism a b ⊆ interior P)
    {W : Set (Fin m → ℝ)} (hW : W ∈ 𝓝ˢ (φ '' prism a b)) {κ : Type} [Fintype κ]
    (g : κ → (Fin m → ℝ) →ᴬ[ℝ] ℝ) (hg : ∀ p ∈ prism a b, ∀ c, g c (φ p) = 0)
    {ψ' : (Fin m → ℝ) → ℝ} (hψ' : IsNbhdFn P Y ψ') :
    ∃ ψ : (Fin m → ℝ) → ℝ, IsNbhdFn P X ψ ∧ (∀ x ∈ P \ W, ψ x = ψ' x) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | ψ x ≤ ε} {x ∈ P | ψ' x ≤ ε},
        (∀ x : {x ∈ P | ψ x ≤ ε}, (x : Fin m → ℝ) ∉ W → (Φ.toHomeomorph x : Fin m → ℝ) = x) ∧
        ∀ x : {x ∈ P | ψ x ≤ ε},
          ((∀ c, g c (Φ.toHomeomorph x : Fin m → ℝ) = 0) ↔ ∀ c, g c (x : Fin m → ℝ) = 0) := by
  classical
  obtain ⟨had, hinj, -, rfl, hCY⟩ := hc
  obtain ⟨n, Λ, ζ, hsum, hφ, hrec, -, hΛe, hζe, -⟩ := exists_prism_coords had hinj 0
  have hC0 := gaugeC_eq_zero_iff Λ ζ a b hsum hφ hrec
  have hF0 := gaugeFC_eq_zero_iff Λ ζ a b (i₀ := i₀) hsum hφ hrec hdeg
  have hCn := gaugeC_nonneg Λ ζ a b
  have hFn : ∀ y, 0 ≤ gaugeFC Λ ζ a b i₀ y := fun y =>
    (hCn y).trans (gaugeC_le_gaugeFC Λ ζ a b i₀ y)
  have hκC : TauCeti.IsPLOn (gaugeC Λ ζ a b) P := isPLOn_gaugeC Λ ζ a b P
  -- domination
  obtain ⟨L₁, hL₁0, hL₁⟩ := exists_le_mul_of_isPLOn hP (isPLOn_gaugeFC Λ ζ a b i₀ P)
    (isPLOn_add hψ'.1 hκC) (fun y hy => add_nonneg (hψ'.2.1 y hy) (hCn y))
    fun y hy h0 => by
      have h1 : ψ' y = 0 := le_antisymm (by linarith [hCn y]) (hψ'.2.1 y hy)
      have h2 : gaugeC Λ ζ a b y = 0 := by linarith [hCn y]
      have hyF : y ∈ φ '' prismKept a b := by
        rw [← hCY]; exact ⟨(hC0 y).1 h2, (hψ'.2.2 y hy).1 h1⟩
      exact (hF0 y).2 hyF
  set L := L₁ + 1
  have hL1 : 1 ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hLψ : ∀ y ∈ P, gaugeFC Λ ζ a b i₀ y ≤ L * (ψ' y + gaugeC Λ ζ a b y) := fun y hy =>
    (hL₁ y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (hψ'.2.1 y hy) (hCn y)))
  -- the open set `U`
  have hCW : φ '' prism a b ⊆ interior W := subset_interior_iff_mem_nhdsSet.2 hW
  set U := interior W ∩ interior P
  have hU : IsOpen U := isOpen_interior.inter isOpen_interior
  have hCU : φ '' prism a b ⊆ U := subset_inter hCW hCint
  have hUP : U ⊆ interior P := inter_subset_right
  -- a lower bound `c` for `κ_C` off `int W`
  obtain ⟨c, hc0, hcW⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ P, y ∉ interior W → c ≤ gaugeC Λ ζ a b y := by
    by_cases hne : (P \ interior W).Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := (hP.isCompact.diff isOpen_interior).exists_isMinOn hne
        (hκC.continuousOn.mono sdiff_subset)
      refine ⟨gaugeC Λ ζ a b y₀, lt_of_le_of_ne (hCn y₀) fun h => hy₀.2 (hCW ((hC0 y₀).1 h.symm)),
        fun y hy hyW => hmin ⟨hy, hyW⟩⟩
    · exact ⟨1, one_pos, fun y hy hyW => absurd ⟨y, hy, hyW⟩ hne⟩
  -- a bound for `ψ'`
  obtain ⟨B, hB⟩ := hP.isCompact.exists_bound_of_continuousOn hψ'.1.continuousOn
  set M := (|B| + 1) / c
  have hM : 0 < M := by positivity
  have hMc : ∀ y ∈ P, c ≤ gaugeC Λ ζ a b y → ψ' y < M * gaugeC Λ ζ a b y := fun y hy hyc => by
    have h1 : ψ' y ≤ |B| := (le_abs_self _).trans ((hB y hy).trans (le_abs_self B))
    have h2 : M * c = |B| + 1 := by simp only [M]; field_simp
    have h3 : M * c ≤ M * gaugeC Λ ζ a b y := mul_le_mul_of_nonneg_left hyc hM.le
    linarith
  set ψ : (Fin m → ℝ) → ℝ := fun y => min (ψ' y) (M * gaugeC Λ ζ a b y)
  have hmin0 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (min u v = 0 ↔ u = 0 ∨ v = 0) := fun u v hu hv => by
    constructor
    · intro h
      rcases min_choice u v with h' | h' <;> rw [h'] at h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h) <;> simp [h, hu, hv]
  have hψPL : TauCeti.IsPLOn ψ P := isPLOn_min hψ'.1 (isPLOn_const_mul hκC M)
  have hψn : ∀ y ∈ P, 0 ≤ ψ y := fun y hy =>
    le_min (hψ'.2.1 y hy) (mul_nonneg hM.le (hCn y))
  have hψ0 : ∀ y ∈ P, ψ y = 0 ↔ y ∈ Y ∪ φ '' prism a b := fun y hy => by
    simp only [ψ]
    rw [hmin0 _ _ (hψ'.2.1 y hy) (mul_nonneg hM.le (hCn y)), mul_eq_zero, hψ'.2.2 y hy, hC0,
      mem_union]
    simp [hM.ne']
  have hψoff : ∀ y ∈ P, c ≤ gaugeC Λ ζ a b y → ψ y = ψ' y := fun y hy hyc =>
    min_eq_left (hMc y hy hyc).le
  refine ⟨ψ, ⟨hψPL, hψn, hψ0⟩, fun y hy => hψoff y hy.1
    (hcW y hy.1 fun h => hy.2 (interior_subset h)), ?_⟩
  -- the functions of the core
  have h8L : 0 < 8 * L := by positivity
  set gY : (Fin m → ℝ) → ℝ := fun y => min (ψ' y) (gaugeFC Λ ζ a b i₀ y / (8 * L))
  set gX : (Fin m → ℝ) → ℝ := fun y => min (gY y) (gaugeC Λ ζ a b y)
  have hgYPL : TauCeti.IsPLOn gY P := isPLOn_min hψ'.1
    ((isPLOn_const_mul (isPLOn_gaugeFC Λ ζ a b i₀ P) (1 / (8 * L))).congr fun y _ => by
      simp only; ring)
  have hgXPL : TauCeti.IsPLOn gX P := isPLOn_min hgYPL hκC
  have hgYn : ∀ y ∈ P, 0 ≤ gY y := fun y hy =>
    le_min (hψ'.2.1 y hy) (div_nonneg (hFn y) h8L.le)
  have hgXn : ∀ y ∈ P, 0 ≤ gX y := fun y hy => le_min (hgYn y hy) (hCn y)
  have hFY : ∀ y, gaugeFC Λ ζ a b i₀ y = 0 → y ∈ Y := fun y h => by
    have := (hF0 y).1 h
    rw [← hCY] at this
    exact this.2
  have hgY0 : ∀ y ∈ P, gY y = 0 ↔ y ∈ Y := fun y hy => by
    simp only [gY]
    rw [hmin0 _ _ (hψ'.2.1 y hy) (div_nonneg (hFn y) h8L.le), div_eq_zero_iff,
      (hψ'.2.2 y hy)]
    constructor
    · rintro (h | h | h)
      · exact h
      · exact hFY y h
      · exact absurd h h8L.ne'
    · exact fun h => Or.inl h
  have hgX0 : ∀ y ∈ P, gX y = 0 ↔ y ∈ Y ∪ φ '' prism a b := fun y hy => by
    simp only [gX]
    rw [hmin0 _ _ (hgYn y hy) (hCn y), hgY0 y hy, hC0, mem_union]
  -- the agreement polyhedron `Q`
  set δ := c / (8 * L)
  have hδ : 0 < δ := by positivity
  have hδc : δ ≤ c := div_le_self hc0.le (by linarith)
  set gQ : (Fin m → ℝ) → ℝ := fun y => max 0 (max (ψ' y + -δ) (c + -gaugeC Λ ζ a b y))
  have hcst : ∀ t : ℝ, TauCeti.IsPLOn (fun _ : Fin m → ℝ => t) P := fun t =>
    (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (Fin m → ℝ) t) P).congr
      fun _ _ => rfl
  have hgPL : TauCeti.IsPLOn gQ P := isPLOn_max (hcst 0)
    (isPLOn_max (isPLOn_add hψ'.1 (hcst _)) (isPLOn_add (hcst _) (isPLOn_neg hκC)))
  set Q := {y ∈ P | gQ y ≤ 0}
  have hQ : IsCompactPolyhedron Q :=
    isCompactPolyhedron_sublevel hP hgPL (fun y _ => le_max_left _ _) 0
  have hQP : Q ⊆ P := fun y hy => hy.1
  have hQmem : ∀ y ∈ Q, ψ' y ≤ δ ∧ c ≤ gaugeC Λ ζ a b y := fun y hy => by
    have h := hy.2
    simp only [gQ, max_le_iff] at h
    constructor <;> linarith [h.2.1, h.2.2]
  have hQgY : ∀ y ∈ Q, gY y = ψ' y := fun y hy => by
    obtain ⟨h1, h2⟩ := hQmem y hy
    refine min_eq_left (h1.trans ?_)
    rw [le_div_iff₀ h8L, div_mul_cancel₀ _ h8L.ne']
    exact h2.trans (gaugeC_le_gaugeFC Λ ζ a b i₀ y)
  have hQgX : ∀ y ∈ Q, ψ y = gX y := fun y hy => by
    obtain ⟨h1, h2⟩ := hQmem y hy
    simp only [gX]
    rw [hψoff y hy.1 h2, hQgY y hy, min_eq_left (h1.trans (hδc.trans h2))]
  -- the preserved polyhedron: the common zero set of the `g` in `P`
  set GV := P ∩ {y | ∀ c : κ ⊕ κ, Sum.elim g (fun c => -g c) c y ≤ 0}
  have hGV : IsCompactPolyhedron GV := hP.inter_convexPolyhedron
    (isConvexPolyhedron_setOf_forall _)
  have hGVP : GV ⊆ P := inter_subset_left
  have hVm : ∀ y ∈ P, (y ∈ GV ↔ ∀ c, g c y = 0) := fun y hy => by
    simp only [GV, mem_inter_iff, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      ContinuousAffineMap.neg_apply, neg_nonpos]
    exact ⟨fun h c => le_antisymm (h.2.1 c) (h.2.2 c), fun h => ⟨hy, fun c => (h c).le,
      fun c => (h c).ge⟩⟩
  have h1 := eventually_exists_sublevel_plEquiv_fix hP hψPL hgXPL hψn hgXn
    (fun y hy => by rw [hψ0 y hy, hgX0 y hy]) (V := fun _ : Unit => GV) (fun _ => hGV)
    (fun _ => hGVP) hQ hQP hQgX
  have h2 := eventually_exists_sublevel_plEquiv_fix hP hgYPL hψ'.1 hgYn hψ'.2.1
    (fun y hy => by rw [hgY0 y hy, hψ'.2.2 y hy]) (V := fun _ : Unit => GV)
    (fun _ => hGV) (fun _ => hGVP) hQ hQP hQgY
  have h3 := eventually_plEquiv_core_corner had hdeg hsum hφ hrec hΛe hζe hP hU hCU hUP hψ'.1
    hψ'.2.1 hL1 hLψ g hg
  filter_upwards [h1, h2, h3, Ioo_mem_nhdsGT hδ] with ε ⟨Φ1, hV1, _, hΦ1⟩ ⟨Φ2, hV2, _, hΦ2⟩
    ⟨Φ3, hΦ3, hΦ3g⟩ ⟨_, hεδ⟩
  refine ⟨Φ1.trans (Φ3.trans Φ2), fun x hxW => ?_, fun x => ?_⟩
  swap
  · show (∀ c, g c (Φ2.toHomeomorph (Φ3.toHomeomorph (Φ1.toHomeomorph x)) : Fin m → ℝ) = 0) ↔ _
    rw [← hVm _ (Φ2.toHomeomorph _).2.1, hV2 (), hVm _ (Φ3.toHomeomorph _).2.1, hΦ3g,
      ← hVm _ (Φ1.toHomeomorph x).2.1, hV1 (), hVm _ x.2.1]
  have hxW' : (x : Fin m → ℝ) ∉ interior W := fun h => hxW (interior_subset h)
  have hxc := hcW x x.2.1 hxW'
  have hxQ : (x : Fin m → ℝ) ∈ Q := by
    refine ⟨x.2.1, ?_⟩
    have := x.2.2
    rw [hψoff x x.2.1 hxc] at this
    simp only [gQ, max_le_iff]
    exact ⟨le_rfl, by linarith, by linarith⟩
  have e1 := hΦ1 x hxQ
  have e3 := hΦ3 (Φ1.toHomeomorph x) (by rw [e1]; exact fun h => hxW' h.1)
  have e2 := hΦ2 (Φ3.toHomeomorph (Φ1.toHomeomorph x)) (by rw [e3, e1]; exact hxQ)
  show (Φ2.toHomeomorph (Φ3.toHomeomorph (Φ1.toHomeomorph x)) : Fin m → ℝ) = x
  rw [e2, e3, e1]

/-- **S0: supported C2 for one corner prism collapse inside `int P`.** -/
theorem supportedC2Stmt : SupportedC2Stmt := by
  intro m P X Y k φ a b i₀ hP hc hdeg hCint W hW ψ' hψ'
  obtain ⟨ψ, hψ, hoff, hev⟩ := supportedC2_corner_pair hP hc hdeg hCint hW (κ := Empty)
    Empty.elim (fun _ _ c => c.elim) hψ'
  refine ⟨ψ, hψ, hoff, ?_⟩
  filter_upwards [hev] with ε ⟨Φ, hΦ, _⟩
  exact ⟨Φ, hΦ⟩

end TopComb
