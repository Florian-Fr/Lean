module

public import TopComb.Kneser.CompleteBox
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Definitions: zero-sum hyperedges, box complexes, `ℂ^⊥[G]`, Kneser hypergraphs

* `IsZeroSum c e`: for a coloring `c : V → G` by a group `G`, the hyperedge `e` has an ordering
  whose product of colors is `1` (§3).
* `boxCx ι H`: the box complex `B(H)` of a hypergraph `H` on `V`, with parts indexed by `ι`, in
  join coordinates on `ι → V → ℝ` (§1.1, §3). A point `x` has `x ≥ 0` and total mass `1`; the
  support of `x` is the face `⋃ᵢ (supp (x i)) × {i}`, and the face condition is the printed one:
  every transversal `a` with `a i ∈ supp (x i)` for all `i` is a hyperedge. When some part is
  empty, there is no transversal and the condition is vacuous.
* `TopComb.partShift g x = fun h => x (g⁻¹ * h)`: the action of `G` by left translation of the
  parts, on the box complex and on `G → ℂ`; `TopComb.groupDeletedJoin G V` is the deleted join
  `(Δ_V)^{*G}_Δ` (`lib/TopComb/Kneser/CompleteBox.lean`).
* `cPerp G`: `ℂ^⊥[G] = {z : G → ℂ | ∑ z = 0}` as a real vector space, with the representation
  `cPerpRep G`; it has real dimension `2|G| − 2` and no nonzero fixed vectors.
* `rootRep p`: the action of `ℤ/p` on `ℂ^{p−1}` in which `k` multiplies the coordinate `j` by
  `ζ^{k(j+1)}`, `ζ = e^{2πi/p}`; its unit sphere is the sphere `S^{2p−3}` of Theorem 1.1.
* `kgHyperedges n F`: the hyperedges of the Kneser hypergraph `KG^n(F)` on the vertex set `F`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

variable {G V : Type*}

/-- A hyperedge `e` is zero-sum for a coloring `c : V → G` if some ordering of its vertices has
product of colors `1` (§3). -/
def IsZeroSum [Monoid G] (c : V → G) (e : Finset V) : Prop :=
  ∃ σ : Fin e.card ≃ e, (List.ofFn fun i => c (σ i)).prod = 1

/-- The box complex `B(H)` (§1.1 and §3), with parts indexed by `ι`, in join coordinates: `x ≥ 0`,
total mass `1`, and if every part is nonempty then every transversal of the supports is a
hyperedge. -/
def boxCx (ι : Type*) [Fintype ι] [Fintype V] [DecidableEq V] (H : Set (Finset V)) :
    Set (ι → V → ℝ) :=
  {x | (∀ i v, 0 ≤ x i v) ∧ ∑ i, ∑ v, x i v = 1 ∧
    ((∀ i, (supp (x i)).Nonempty) → ∀ a : ι → V, (∀ i, a i ∈ supp (x i)) → univ.image a ∈ H)}

theorem partShift_mem_boxCx [Group G] [Fintype G] [Fintype V] [DecidableEq V]
    {H : Set (Finset V)} (g : G) {x : G → V → ℝ} (hx : x ∈ boxCx G H) :
    partShift g x ∈ boxCx G H := by
  refine ⟨fun h v => hx.1 _ v, ?_, fun hne a ha => ?_⟩
  · rw [← hx.2.1]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => rfl
  · have himg : univ.image (fun h => a (g * h)) = univ.image a := by
      ext v
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨h, hh⟩ => ⟨g * h, hh⟩, fun ⟨h, hh⟩ => ⟨g⁻¹ * h, by simpa using hh⟩⟩
    rw [← himg]
    exact hx.2.2 (fun h => by simpa using hne (g * h)) _ fun h => by simpa using ha (g * h)

/-- The deleted join lies in the box complex of the complete `|G|`-uniform hypergraph. -/
theorem groupDeletedJoin_subset_boxCx [Fintype G] [Fintype V] [DecidableEq V]
    {H : Set (Finset V)} (hH : ∀ e : Finset V, e.card = Fintype.card G → e ∈ H) :
    groupDeletedJoin G V ⊆ boxCx G H := by
  intro x hx
  refine ⟨hx.1, hx.2.1, fun _ a ha => hH _ ?_⟩
  rw [card_image_of_injective _ fun g h hgh => ?_, card_univ]
  by_contra hne
  exact disjoint_left.mp (hx.2.2 g h hne) (ha g) (hgh ▸ ha h)

/-! ## `ℂ^⊥[G]` -/

section CPerp

variable (G) [Fintype G]

/-- The sum of the coordinates, as a real-linear map `(G → ℂ) → ℂ`. -/
def coordSum : (G → ℂ) →ₗ[ℝ] ℂ :=
  ∑ g, (LinearMap.proj g : (G → ℂ) →ₗ[ℝ] ℂ)

@[simp] theorem coordSum_apply (z : G → ℂ) : coordSum G z = ∑ g, z g := by
  simp [coordSum]

/-- `ℂ^⊥[G] = {z : G → ℂ | ∑_g z_g = 0}`, as a real vector space. -/
def cPerp : Submodule ℝ (G → ℂ) :=
  LinearMap.ker (coordSum G)

variable {G}

theorem mem_cPerp {z : G → ℂ} : z ∈ cPerp G ↔ ∑ g, z g = 0 := by
  simp [cPerp]

/-- `ℂ^⊥[G]` has real dimension `2|G| − 2`. -/
theorem finrank_cPerp [Nonempty G] : Module.finrank ℝ (cPerp G) = 2 * Fintype.card G - 2 := by
  classical
  obtain ⟨g₀⟩ := ‹Nonempty G›
  have hsurj : Function.Surjective (coordSum G) := fun w =>
    ⟨Pi.single g₀ w, by simp [Finset.sum_pi_single']⟩
  have h := LinearMap.finrank_range_add_finrank_ker (coordSum G)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Complex.finrank_real_complex,
    Module.finrank_pi_fintype] at h
  simp only [Complex.finrank_real_complex, sum_const, card_univ, smul_eq_mul] at h
  change Module.finrank ℝ (cPerp G) = _
  unfold cPerp
  omega

variable [Group G]

theorem partShift_mem_cPerp (g : G) {z : G → ℂ} (hz : z ∈ cPerp G) : partShift g z ∈ cPerp G := by
  rw [mem_cPerp] at hz ⊢
  rw [← hz]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => rfl

variable (G) in
/-- The left regular representation of `G` on `ℂ^⊥[G]`. -/
def cPerpRep : Representation ℝ G (cPerp G) where
  toFun g :=
    { toFun := fun z => ⟨partShift g z, partShift_mem_cPerp g z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext z h
    change partShift (1 : G) (z : G → ℂ) h = (z : G → ℂ) h
    simp
  map_mul' g g' := by
    ext z h
    change partShift (g * g') (z : G → ℂ) h = partShift g (partShift g' (z : G → ℂ)) h
    simp [mul_assoc]

@[simp] theorem cPerpRep_apply (g : G) (z : cPerp G) :
    ((cPerpRep G g z : cPerp G) : G → ℂ) = partShift g z := rfl

/-- The origin is the only fixed vector of `ℂ^⊥[G]`. -/
theorem eq_zero_of_cPerpRep_fixed (z : cPerp G) (hz : ∀ g, cPerpRep G g z = z) : z = 0 := by
  have hconst : ∀ g, (z : G → ℂ) g = (z : G → ℂ) 1 := by
    intro g
    have h := congrFun (congrArg Subtype.val (hz g)) g
    simpa using h.symm
  have hsum := mem_cPerp.mp z.2
  simp only [hconst, sum_const, card_univ, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero,
    Fintype.card_ne_zero, false_or] at hsum
  ext g
  simp [hconst g, hsum]

end CPerp

/-! ## The sphere `S^{2p−3}` with the action of the `p`-th roots of unity -/

section Roots

variable (p : ℕ) [NeZero p]

/-- The action of `ℤ/p` on `ℂ^{p−1}` by the nontrivial `p`-th roots of unity: `k` multiplies the
coordinate `j` by `ζ^{k(j+1)}`, where `ζ = e^{2πi/p}` (§1.1). -/
def rootRep : Representation ℝ (Multiplicative (ZMod p)) (EuclideanSpace ℂ (Fin (p - 1))) where
  toFun k :=
    { toFun := fun z => WithLp.toLp 2 fun j =>
        ZMod.stdAddChar (Multiplicative.toAdd k * (((j : ℕ) + 1 : ℕ) : ZMod p)) * z j
      map_add' := fun z w => by
        ext j
        simp [mul_add]
      map_smul' := fun a z => by
        ext j
        simp only [PiLp.smul_apply, RingHom.id_apply]
        rw [Complex.real_smul, Complex.real_smul]
        ring }
  map_one' := by
    ext z j
    simp
  map_mul' k k' := by
    ext z j
    change ZMod.stdAddChar (Multiplicative.toAdd (k * k') * (((j : ℕ) + 1 : ℕ) : ZMod p)) * z j =
      ZMod.stdAddChar (Multiplicative.toAdd k * (((j : ℕ) + 1 : ℕ) : ZMod p)) *
        (ZMod.stdAddChar (Multiplicative.toAdd k' * (((j : ℕ) + 1 : ℕ) : ZMod p)) * z j)
    rw [toAdd_mul, add_mul, AddChar.map_add_eq_mul]
    ring

variable {p}

theorem rootRep_apply (k : Multiplicative (ZMod p)) (z : EuclideanSpace ℂ (Fin (p - 1)))
    (j : Fin (p - 1)) :
    rootRep p k z j =
      ZMod.stdAddChar (Multiplicative.toAdd k * (((j : ℕ) + 1 : ℕ) : ZMod p)) * z j := rfl

theorem norm_rootRep (k : Multiplicative (ZMod p)) (z : EuclideanSpace ℂ (Fin (p - 1))) :
    ‖rootRep p k z‖ = ‖z‖ := by
  simp only [EuclideanSpace.norm_eq, rootRep_apply, norm_mul, ZMod.stdAddChar_apply,
    Circle.norm_coe, one_mul]

/-- For `p` prime, `ℤ/p` acts freely on `ℂ^{p−1} ∖ 0`. -/
theorem rootRep_free [Fact p.Prime] (k : Multiplicative (ZMod p))
    (z : EuclideanSpace ℂ (Fin (p - 1))) (hz : z ≠ 0) (hk : rootRep p k z = z) : k = 1 := by
  by_contra hk1
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (by ext j; simp [h j])
  have h1 : ZMod.stdAddChar (Multiplicative.toAdd k * (((j : ℕ) + 1 : ℕ) : ZMod p)) = 1 := by
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin (p - 1)) => w j) hk
    simp only [rootRep_apply] at h
    exact (mul_eq_right₀ hj).mp h
  have h0 : Multiplicative.toAdd k * ((j : ℕ) + 1 : ℕ) = 0 := by
    apply ZMod.injective_stdAddChar
    rw [h1, AddChar.map_zero_eq_one]
  have hk0 : Multiplicative.toAdd k ≠ 0 := fun h => hk1 (by simpa using h)
  have hj0 : (((j : ℕ) + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have := j.2
    have := (Fact.out : p.Prime).two_le
    omega
  exact mul_ne_zero hk0 hj0 h0

end Roots

/-! ## Kneser hypergraphs -/

/-- The hyperedges of the `n`-uniform Kneser hypergraph `KG^n(F)` on the vertex set `F`: `n`
pairwise disjoint members of `F`. -/
def kgHyperedges {α : Type*} (n : ℕ) (F : Set (Finset α)) : Set (Finset F) :=
  {e | e.card = n ∧ ∀ A ∈ e, ∀ B ∈ e, A ≠ B → Disjoint (A : Finset α) B}

end ZeroSumRamsey
