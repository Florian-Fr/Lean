module

public import ZeroSumRamsey.Defs
public import TopComb.Kneser.KrizWidth
public import TopComb.Kneser.Box

/-!
# Kříž's bounds: before Theorem 1.3 and the first sentence of Remark 3.5

* `kriz_inequality`: Kříž's inequality `(n − 1) χ(KG^n(F)) ≥ cd^n(F)` for `n ≥ 2` and `∅ ∉ F`,
  quoted before Theorem 1.3. It is Kříž's theorem in the library,
  `TopComb.krizWidth_le_familyChromatic` (Kříž's width is `cd^n(F)`), with the chromatic number
  of the Kneser family bounded by that of the hypergraph `KG^n(F)`
  (`familyChromatic_le_hypergraphChromatic`).
* `colorPerp G c`, `colorRep G c`: the representation `{y : G → ℝ^c | ∑_g y_g = 0}` of `G` by left
  translation of the parts, of dimension `(|G| − 1) c`; for `G = ℤ/p`, `p` prime, it is free away
  from `0` (`colorRep_free`).
* `colorBoxMap col`: for a proper `c`-coloring `col` of an `|G|`-uniform hypergraph `H`, the color
  masses of the parts minus their average, a linear equivariant map `B(H) → colorPerp G c ∖ 0`.
* `boxSphereDims p H`: the dimensions `d` of the spheres `S^d` with a free `ℤ/p`-action, the unit
  spheres of `(d + 1)`-dimensional real representations free away from `0`, that receive a
  `ℤ/p`-equivariant map from `B(H)`.
* `remark_3_5_kriz`: the first sentence of Remark 3.5, `χ(H) ≥ (d + 1)/(p − 1)` for the least such
  `d`, and `remark_3_5_three_le`: `d ≥ 2p − 2` gives `χ(H) ≥ 3`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

/-! ## Kříž's inequality -/

section KrizInequality

/-- The chromatic number of the Kneser family `[F, n]` is at most that of the Kneser hypergraph
`KG^n(F)`: a proper coloring of `KG^n(F)` colors every `n` pairwise disjoint members with at least
two colors. -/
theorem familyChromatic_le_hypergraphChromatic {n m : ℕ} (hn : 2 ≤ n)
    (F : Set (Finset (Fin m))) [Fintype F] (hF : ∅ ∉ F) :
    familyChromatic n F ≤ hypergraphChromatic (kgHyperedges n F) := by
  classical
  obtain ⟨col, hcol⟩ := hypergraphColorable_chromatic (kgHyperedges n F)
    (fun e he => he.1 ▸ hn)
  refine csInf_le (OrderBot.bddBelow _) ⟨fun A => if h : A ∈ F then col ⟨A, h⟩ else 0,
    fun A hA => by simp [hA], fun σ hσ hdisj => ?_⟩
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have hd := hdisj i j hne
    rw [hij, disjoint_self, Finset.bot_eq_empty] at hd
    exact hF (hd ▸ hσ j)
  let s : Fin n → F := fun i => ⟨σ i, hσ i⟩
  have hsinj : Function.Injective s := fun i j h => hinj (congrArg Subtype.val h)
  have he : univ.image s ∈ kgHyperedges n F := by
    refine ⟨by rw [card_image_of_injective _ hsinj, card_univ, Fintype.card_fin], ?_⟩
    intro A hA B hB hAB
    obtain ⟨i, -, rfl⟩ := mem_image.mp hA
    obtain ⟨j, -, rfl⟩ := mem_image.mp hB
    exact hdisj i j fun h => hAB (h ▸ rfl)
  obtain ⟨u, hu, v, hv, hne⟩ := hcol _ he
  obtain ⟨i, -, rfl⟩ := mem_image.mp hu
  obtain ⟨j, -, rfl⟩ := mem_image.mp hv
  refine ⟨i, j, ?_⟩
  simp only [hσ i, hσ j, dite_true]
  exact fun h => hne (Fin.ext h)

/-- **Kříž's inequality** (quoted before Theorem 1.3). For `n ≥ 2` and a set system `F` on `[m]`
with `∅ ∉ F`, `(n − 1) χ(KG^n(F)) ≥ cd^n(F)`. -/
theorem kriz_inequality {n m : ℕ} (hn : 2 ≤ n) (F : Set (Finset (Fin m))) [Fintype F]
    (hF : ∅ ∉ F) :
    colorabilityDefect n F ≤ (n - 1) * hypergraphChromatic (kgHyperedges n F) := by
  rw [← krizWidth_eq_colorabilityDefect]
  exact (krizWidth_le_familyChromatic hn hF).trans
    (Nat.mul_le_mul_left _ (familyChromatic_le_hypergraphChromatic hn F hF))

end KrizInequality

/-! ## The color representation -/

section ColorRep

variable (G : Type) [Fintype G] (c : ℕ)

/-- The sum of the parts, `y ↦ ∑_g y_g`, as a linear map `(G → ℝ^c) → ℝ^c`. -/
def partSum : (G → Fin c → ℝ) →ₗ[ℝ] (Fin c → ℝ) :=
  ∑ g, (LinearMap.proj g : (G → Fin c → ℝ) →ₗ[ℝ] (Fin c → ℝ))

@[simp] theorem partSum_apply (y : G → Fin c → ℝ) : partSum G c y = ∑ g, y g := by
  simp [partSum]

/-- `{y : G → ℝ^c | ∑_g y_g = 0}`, the `c`-fold sum of the reduced regular representation. -/
def colorPerp : Submodule ℝ (G → Fin c → ℝ) :=
  LinearMap.ker (partSum G c)

variable {G c}

theorem mem_colorPerp {y : G → Fin c → ℝ} : y ∈ colorPerp G c ↔ ∑ g, y g = 0 := by
  simp [colorPerp]

/-- `colorPerp G c` has real dimension `(|G| − 1) c`. -/
theorem finrank_colorPerp [Nonempty G] :
    Module.finrank ℝ (colorPerp G c) = (Fintype.card G - 1) * c := by
  classical
  obtain ⟨g₀⟩ := ‹Nonempty G›
  have hsurj : Function.Surjective (partSum G c) := fun w =>
    ⟨Pi.single g₀ w, by simp [Finset.sum_pi_single']⟩
  have h := LinearMap.finrank_range_add_finrank_ker (partSum G c)
  have hpi : Module.finrank ℝ (G → Fin c → ℝ) = Fintype.card G * c := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hpi, Module.finrank_fin_fun] at h
  change Module.finrank ℝ (colorPerp G c) = _
  unfold colorPerp
  rw [Nat.sub_mul, one_mul]
  omega

variable [Group G]

theorem partShift_mem_colorPerp (g : G) {y : G → Fin c → ℝ} (hy : y ∈ colorPerp G c) :
    partShift g y ∈ colorPerp G c := by
  rw [mem_colorPerp] at hy ⊢
  rw [← hy]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => rfl

variable (G c) in
/-- The representation of `G` on `colorPerp G c` by left translation of the parts. -/
def colorRep : Representation ℝ G (colorPerp G c) where
  toFun g :=
    { toFun := fun y => ⟨partShift g y, partShift_mem_colorPerp g y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext y h
    change partShift (1 : G) (y : G → Fin c → ℝ) h _ = (y : G → Fin c → ℝ) h _
    simp
  map_mul' g g' := by
    ext y h
    change partShift (g * g') (y : G → Fin c → ℝ) h _ =
      partShift g (partShift g' (y : G → Fin c → ℝ)) h _
    simp [mul_assoc]

@[simp] theorem colorRep_apply (g : G) (y : colorPerp G c) :
    ((colorRep G c g y : colorPerp G c) : G → Fin c → ℝ) = partShift g y := rfl

omit [Fintype G] in
/-- A vector of `G → ℝ^c` fixed by `g` is constant along the subgroup generated by `g`; if `g`
generates `G`, it is constant. -/
theorem eq_of_partShift_eq {α : Type*} {g : G} (hg : Subgroup.zpowers g = ⊤) {y : G → α}
    (hy : partShift g y = y) (h : G) : y h = y 1 := by
  let S : Subgroup G :=
    { carrier := {k | ∀ h, y (k * h) = y h}
      mul_mem' := fun {a b} ha hb h => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [mul_assoc, ha, hb]
      one_mem' := fun h => by simp
      inv_mem' := fun {a} ha h => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [← ha (a⁻¹ * h), mul_inv_cancel_left] }
  have hgS : g ∈ S := by
    have hinv : g⁻¹ ∈ S := fun h => congrFun hy h
    simpa using S.inv_mem hinv
  have hS : (⊤ : Subgroup G) ≤ S := hg ▸ (Subgroup.zpowers_le.mpr hgS)
  simpa using hS (Subgroup.mem_top h) 1

/-- For `G = ℤ/p`, `p` prime, the action on `colorPerp G c` is free away from `0`. -/
theorem colorRep_free {p : ℕ} [Fact p.Prime] (g : Multiplicative (ZMod p))
    (y : colorPerp (Multiplicative (ZMod p)) c) (hy : y ≠ 0)
    (hg : colorRep (Multiplicative (ZMod p)) c g y = y) : g = 1 := by
  by_contra hg1
  have htop : Subgroup.zpowers g = ⊤ :=
    zpowers_eq_top_of_prime_card (p := p)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]) hg1
  have hconst := eq_of_partShift_eq htop (congrArg Subtype.val hg)
  apply hy
  have hsum := mem_colorPerp.mp y.2
  rw [Finset.sum_congr rfl fun h _ => hconst h, sum_const, card_univ] at hsum
  have hp : (Fintype.card (Multiplicative (ZMod p)) : ℝ) ≠ 0 := by
    simp [(Fact.out : p.Prime).ne_zero]
  have h1 : (y : Multiplicative (ZMod p) → Fin c → ℝ) 1 = 0 := by
    rw [nsmul_eq_mul] at hsum
    funext κ
    have := congrFun hsum κ
    simp only [Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left hp
  ext h κ
  simp [hconst h, h1]

end ColorRep

/-! ## The color map on the box complex -/

section ColorMap

variable {G : Type} [Fintype G] [Group G] {V : Type} [Fintype V] [DecidableEq V] {c : ℕ}

/-- The mass of each color in each part: `m(x)_{g,κ} = ∑_{col v = κ} x_g(v)`. -/
def colorMass (col : V → Fin c) : (G → V → ℝ) →ₗ[ℝ] (G → Fin c → ℝ) where
  toFun x g κ := ∑ v ∈ univ.filter (fun v => col v = κ), x g v
  map_add' x x' := by ext g κ; simp [sum_add_distrib]
  map_smul' a x := by ext g κ; simp [mul_sum]

/-- The color masses minus their average over the parts, a linear map into `colorPerp G c`. -/
def colorBoxMap (col : V → Fin c) : (G → V → ℝ) →ₗ[ℝ] colorPerp G c :=
  LinearMap.codRestrict (colorPerp G c)
    (colorMass col - (Fintype.card G : ℝ)⁻¹ • (LinearMap.pi fun _ => partSum G c ∘ₗ colorMass col))
    fun x => by
      rw [mem_colorPerp]
      ext κ
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.pi_apply,
        LinearMap.comp_apply, partSum_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Pi.zero_apply]
      have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      ring

omit [DecidableEq V] in
theorem coe_colorBoxMap (col : V → Fin c) (x : G → V → ℝ) (g : G) (κ : Fin c) :
    (colorBoxMap col x : G → Fin c → ℝ) g κ =
      colorMass col x g κ - (Fintype.card G : ℝ)⁻¹ * ∑ g', colorMass col x g' κ := by
  simp [colorBoxMap, Finset.sum_apply]

omit [Fintype G] [DecidableEq V] in
theorem colorMass_partShift (col : V → Fin c) (g : G) (x : G → V → ℝ) :
    colorMass col (partShift g x) = partShift g (colorMass col x) := rfl

omit [DecidableEq V] in
/-- The color map is equivariant. -/
theorem colorBoxMap_partShift (col : V → Fin c) (g : G) (x : G → V → ℝ) :
    colorBoxMap col (partShift g x) = colorRep G c g (colorBoxMap col x) := by
  apply Subtype.ext
  funext h κ
  rw [colorRep_apply, partShift_apply, coe_colorBoxMap, coe_colorBoxMap, colorMass_partShift,
    partShift_apply]
  congr 2
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => rfl

/-- A zero of the color map on `B(H)` would give a monochromatic hyperedge: the color masses of
all parts agree, so some color has positive mass in every part, every part is nonempty, and a
transversal of that color is a hyperedge. -/
theorem colorBoxMap_ne_zero {H : Set (Finset V)} (col : V → Fin c)
    (hcol : IsHypergraphColoring H col) {x : G → V → ℝ} (hx : x ∈ boxCx G H) :
    colorBoxMap col x ≠ 0 := by
  intro hz
  have heq : ∀ g κ, colorMass col x g κ =
      (Fintype.card G : ℝ)⁻¹ * ∑ g', colorMass col x g' κ := fun g κ => by
    have := congrFun (congrFun (congrArg Subtype.val hz) g) κ
    rw [coe_colorBoxMap] at this
    simpa [sub_eq_zero] using this
  -- some part has a vertex of positive mass, of color `κ`
  obtain ⟨g₀, -, hg₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun g _ => Finset.sum_nonneg (fun v _ => hx.1 g v))).mp
    (show 0 < ∑ g, ∑ v, x g v by rw [hx.2.1]; norm_num)
  obtain ⟨v₀, -, hv₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => hx.1 g₀ v)).mp hg₀
  set κ := col v₀
  have hmass : ∀ g, 0 < colorMass col x g κ := by
    have hpos : 0 < colorMass col x g₀ κ :=
      hv₀.trans_le (Finset.single_le_sum (f := fun v => x g₀ v) (fun w _ => hx.1 g₀ w)
        (Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩))
    intro g
    rw [heq g]
    rwa [heq g₀] at hpos
  have hchoice : ∀ g, ∃ w, col w = κ ∧ 0 < x g w := fun g => by
    obtain ⟨w, hw, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => hx.1 g v)).mp (hmass g)
    exact ⟨w, (Finset.mem_filter.mp hw).2, hpos⟩
  choose w hwcol hwpos using hchoice
  have hws : ∀ g, w g ∈ supp (x g) := fun g => by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hwpos g).ne'
  have he := hx.2.2 (fun g => ⟨w g, hws g⟩) w hws
  obtain ⟨a, ha, b, hb, hne⟩ := hcol _ he
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
  exact hne ((hwcol i).trans (hwcol j).symm)

end ColorMap

/-! ## The first sentence of Remark 3.5 -/

section Remark35

variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]

variable (p) in
/-- The dimensions `d` of the spheres `S^d` with a free `ℤ/p`-action that receive a continuous
`ℤ/p`-equivariant map from `B(H)`. As in Lemma 4.1, `S^d` is the unit sphere of a real
representation `U` of `ℤ/p` of dimension `d + 1` that is free away from `0`, and a map to `S(U)` is
recorded as a map to `U ∖ 0`. -/
def boxSphereDims (H : Set (Finset V)) : Set ℕ :=
  {d | ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : FiniteDimensional ℝ U)
      (ρ : Representation ℝ (Multiplicative (ZMod p)) U),
      (∀ g u, u ≠ 0 → ρ g u = u → g = 1) ∧ Module.finrank ℝ U = d + 1 ∧
      ∃ h : (Multiplicative (ZMod p) → V → ℝ) → U,
        ContinuousOn h (boxCx (Multiplicative (ZMod p)) H) ∧
        (∀ x ∈ boxCx (Multiplicative (ZMod p)) H, h x ≠ 0) ∧
        ∀ g, ∀ x ∈ boxCx (Multiplicative (ZMod p)) H, h (partShift g x) = ρ g (h x)}

/-- A proper `c`-coloring, `c ≥ 1`, of a hypergraph gives a `ℤ/p`-equivariant map from `B(H)` to
the sphere `S((p − 1) c − 1)` of `colorPerp (ℤ/p) c`. -/
theorem mem_boxSphereDims_of_colorable {H : Set (Finset V)} {c : ℕ}
    (hc : 1 ≤ c) (hcol : HypergraphColorable H c) :
    (p - 1) * c - 1 ∈ boxSphereDims p H := by
  obtain ⟨col, hcol⟩ := hcol
  have hp := (Fact.out : p.Prime).two_le
  refine ⟨colorPerp (Multiplicative (ZMod p)) c, inferInstance, inferInstance, inferInstance,
    colorRep _ c, fun g y hy hg => colorRep_free g y hy hg, ?_, colorBoxMap col,
    (colorBoxMap col).continuous_of_finiteDimensional.continuousOn,
    fun x hx => colorBoxMap_ne_zero col hcol hx,
    fun g x _ => colorBoxMap_partShift col g x⟩
  rw [finrank_colorPerp]
  simp only [Fintype.card_multiplicative, ZMod.card]
  have : 1 ≤ (p - 1) * c := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  omega

/-- **Remark 3.5, first sentence** (Kříž, Theorems 2.2 and 2.6 of the cited paper). Let `p` be a
prime and `H` a `p`-uniform hypergraph on a nonempty vertex set. The least dimension `d` of a
sphere `S^d` with a free `ℤ/p`-action that receives a `ℤ/p`-equivariant map from `B(H)` exists,
and `χ(H) ≥ (d + 1)/(p − 1)`. -/
theorem remark_3_5_kriz [Nonempty V] (H : Set (Finset V))
    (hH : ∀ e ∈ H, e.card = p) :
    ∃ d, IsLeast (boxSphereDims p H) d ∧ ((d : ℝ) + 1) / (p - 1) ≤ hypergraphChromatic H := by
  have hp := (Fact.out : p.Prime).two_le
  have hcol := hypergraphColorable_chromatic H fun e he => (hH e he).symm ▸ hp
  have hc : 1 ≤ hypergraphChromatic H := by
    by_contra h0
    obtain ⟨col, -⟩ := hcol
    rw [show hypergraphChromatic H = 0 by omega] at col
    exact (col (Classical.arbitrary V)).elim0
  have hmem := mem_boxSphereDims_of_colorable (p := p) hc hcol
  refine ⟨sInf (boxSphereDims p H), ⟨Nat.sInf_mem ⟨_, hmem⟩, fun d hd => Nat.sInf_le hd⟩, ?_⟩
  have hle : sInf (boxSphereDims p H) + 1 ≤ (p - 1) * hypergraphChromatic H := by
    have := Nat.sInf_le hmem
    have : 1 ≤ (p - 1) * hypergraphChromatic H :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [div_le_iff₀ hp1]
  have : ((sInf (boxSphereDims p H) + 1 : ℕ) : ℝ) ≤ (((p - 1) * hypergraphChromatic H : ℕ) : ℝ) :=
    by exact_mod_cast hle
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this
  linarith

/-- **Remark 3.5, second sentence**, one direction: if no sphere of dimension below `2p − 2` with a
free `ℤ/p`-action receives an equivariant map from `B(H)` (the condition of Theorem 1.1), then
Kříž's bound gives `χ(H) ≥ 3`. -/
theorem remark_3_5_three_le [Nonempty V] (H : Set (Finset V))
    (hH : ∀ e ∈ H, e.card = p) (hd : ∀ d ∈ boxSphereDims p H, 2 * p - 2 ≤ d) :
    3 ≤ hypergraphChromatic H := by
  obtain ⟨d, hdl, hbound⟩ := remark_3_5_kriz H hH
  have hp := (Fact.out : p.Prime).two_le
  have h2 := hd d hdl.1
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [div_le_iff₀ hp1] at hbound
  have h2' : (2 * (p : ℝ) - 2) ≤ d := by
    have : ((2 * p - 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast h2
    push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * p)] at this
    linarith
  by_contra hlt
  have hle : (hypergraphChromatic H : ℝ) ≤ 2 := by
    exact_mod_cast (by omega : hypergraphChromatic H ≤ 2)
  nlinarith

end Remark35

end ZeroSumRamsey
