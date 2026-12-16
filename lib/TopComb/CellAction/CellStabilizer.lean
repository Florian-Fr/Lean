module

public import TauCeti.Topology.CWComplex.Classical.OpenCells
public import TopComb.Prime.Cyclic
public import TopComb.Prime.TargetComplex
public import TopComb.Connectivity.Bridge
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Free actions of finite groups fix no open cell

Let a finite group `G` act freely on a CW complex `E` by homeomorphisms. Then no `g ≠ 1` carries
an open cell onto itself (`TopComb.CellAction.eq_one_of_smul_openCell_eq`). Otherwise a power `h`
of `g` of prime order `p` carries the open cell `e` onto itself, and through the characteristic
map, a homeomorphism of the open unit ball `B` of `Fin n → ℝ` onto `e`, the powers of `h` give a
free action of `ℤ/p = ⟨(0 1 ⋯ p−1)⟩` on `B`. The map `v ↦ (c_j • v − mean)_{j ∈ Fin p}`, where
`c_j` is the rotation carrying `j` to `0`, is a `ℤ/p`-map from `B` to `W_p^{⊕n}` for the cyclic
shift. Since `B` is convex, hence contractible, Dold's theorem
(`TopComb.exists_eq_zero_of_cyclic_map`) gives a zero, which is a point of `B` fixed by every
rotation: `h` fixes a point of `e`, a contradiction.

With the permutation of open cells by cellular homeomorphisms
(`TopComb.CellAction.exists_smul_openCell_eq`), a free cellular action of a finite group on a
finite CW complex in the sense of J. Matoušek, *Using the Borsuk–Ulam Theorem* (2003), pp. 94 and
149, has free orbits of cells: the cells of one orbit have pairwise disjoint interiors.
-/

noncomputable section

open Metric Set Topology Topology.RelCWComplex TauCeti
open scoped Pointwise

universe u

namespace TopComb.CellAction

/-! ### The rotation group `⟨(0 1 ⋯ p−1)⟩` -/

/-- The cyclic group `⟨(0 1 ⋯ p−1)⟩ ≤ 𝔖_p`. -/
abbrev Rot (p : ℕ) : Subgroup (Equiv.Perm (Fin p)) := Subgroup.zpowers (finRotate p)

variable {p : ℕ}

theorem rot_mul_comm (a b : Rot p) : a * b = b * a := by
  obtain ⟨a, m, rfl⟩ := a
  obtain ⟨b, k, rfl⟩ := b
  exact Subtype.ext (Commute.zpow_zpow_self (finRotate p) m k).eq

/-- The rotation group acts freely on `Fin p`: two rotations agreeing at one point are equal. -/
theorem rot_eq_of_apply_eq (hp : 2 ≤ p) {a b : Rot p} {j : Fin p}
    (h : (a : Equiv.Perm (Fin p)) j = (b : Equiv.Perm (Fin p)) j) : a = b := by
  have hc : ((b⁻¹ * a : Rot p) : Equiv.Perm (Fin p)) j = j := by
    simp [Equiv.Perm.mul_apply, h]
  have hall (i : Fin p) : ((b⁻¹ * a : Rot p) : Equiv.Perm (Fin p)) i = i := by
    obtain ⟨d, hd, rfl⟩ := exists_mem_zpowers_finRotate_apply_eq hp j i
    have hcomm := congrArg (fun x : Rot p => (x : Equiv.Perm (Fin p)) j)
      (rot_mul_comm (b⁻¹ * a) ⟨d, hd⟩)
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply] at hcomm hc ⊢
    rw [hcomm, hc]
  have h1 : b⁻¹ * a = 1 := Subtype.ext (Equiv.ext hall)
  exact (inv_mul_eq_one.1 h1).symm

/-- The point `0` of `Fin p`, for `p ≥ 2`. -/
def finZero (hp : 2 ≤ p) : Fin p := ⟨0, by omega⟩

/-- The rotation carrying `j` to `0`. -/
def rotTo (hp : 2 ≤ p) (j : Fin p) : Rot p :=
  ⟨(exists_mem_zpowers_finRotate_apply_eq hp j (finZero hp)).choose,
    (exists_mem_zpowers_finRotate_apply_eq hp j (finZero hp)).choose_spec.1⟩

theorem rotTo_apply (hp : 2 ≤ p) (j : Fin p) :
    ((rotTo hp j : Rot p) : Equiv.Perm (Fin p)) j = finZero hp :=
  (exists_mem_zpowers_finRotate_apply_eq hp j (finZero hp)).choose_spec.2

theorem rotTo_symm_apply (hp : 2 ≤ p) (σ : Rot p) (j : Fin p) :
    rotTo hp ((σ : Equiv.Perm (Fin p)).symm j) = rotTo hp j * σ := by
  refine rot_eq_of_apply_eq hp (j := (σ : Equiv.Perm (Fin p)).symm j) ?_
  rw [rotTo_apply, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, rotTo_apply]

theorem rotTo_finZero (hp : 2 ≤ p) : rotTo hp (finZero hp) = 1 :=
  rot_eq_of_apply_eq hp (j := finZero hp) (by rw [rotTo_apply]; rfl)

/-! ### Free actions fix no open cell -/

variable {E : Type u} [TopologicalSpace E] [CWComplex (univ : Set E)]
  {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- **A free action of a finite group carries no open cell onto itself.** If a finite group `G`
acts freely on a CW complex `E` by homeomorphisms and `g • e = e` for an open cell `e`, then
`g = 1`. -/
theorem eq_one_of_smul_openCell_eq [Finite G] (hfree : IsFreeAction G E) {n : ℕ}
    {i : cell (univ : Set E) n} {g : G} (hg : g • openCell n i = openCell n i) : g = 1 := by
  classical
  by_contra hg1
  let S := MulAction.stabilizer G (openCell n i)
  have hgS : g ∈ S := hg
  -- A power `h` of `g` of prime order `p`.
  have hk : orderOf g ≠ 1 := fun h ↦ hg1 (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk
  set h := g ^ (orderOf g / p) with hh
  have hord : orderOf h = p := orderOf_pow_orderOf_div (orderOf_pos g).ne' hpk
  have hhS : h ∈ S := S.pow_mem hgS _
  have hh1 : h ≠ 1 := fun e ↦ hp.one_lt.ne' (by rw [← hord, e, orderOf_one])
  -- The homomorphism from the rotation group sending the generator to `h`.
  let γ₀ : Rot p := ⟨finRotate p, Subgroup.mem_zpowers _⟩
  have hgen : ∀ x : Rot p, x ∈ Subgroup.zpowers γ₀ := by
    rintro ⟨x, m, rfl⟩
    exact ⟨m, Subtype.ext (by simp [γ₀])⟩
  have hdvd : orderOf h ∣ orderOf γ₀ := by
    rw [Subgroup.orderOf_mk, hord, ← Nat.card_zpowers, natCard_zpowers_finRotate hp.two_le]
  let ρ : Rot p →* G := monoidHomOfForallMemZpowers hgen hdvd
  have hρgen : ρ γ₀ = h := monoidHomOfForallMemZpowers_apply_gen hgen hdvd
  have hρS (γ : Rot p) : ρ γ • openCell n i = openCell n i := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hgen γ)
    rw [← hm, map_zpow, hρgen]
    exact S.zpow_mem hhS m
  -- The action of the rotation group on the open ball, through the characteristic map.
  let e := openCellHomeomorph (C := (univ : Set E)) n i
  have hmem (γ : Rot p) (y : openCell (C := (univ : Set E)) n i) :
      ρ γ • (y : E) ∈ openCell n i := by
    have := smul_mem_smul_set (a := ρ γ) y.2
    rwa [hρS γ] at this
  let act : Rot p → ball (0 : Fin n → ℝ) 1 → ball (0 : Fin n → ℝ) 1 :=
    fun γ v ↦ e.symm ⟨ρ γ • (e v : E), hmem γ (e v)⟩
  let _ : MulAction (Rot p) (ball (0 : Fin n → ℝ) 1) :=
    { smul := act
      one_smul := fun v ↦ by
        change e.symm ⟨ρ 1 • (e v : E), _⟩ = v
        simp only [map_one, one_smul, Subtype.coe_eta, Homeomorph.symm_apply_apply]
      mul_smul := fun a b v ↦ by
        change e.symm ⟨ρ (a * b) • (e v : E), _⟩ =
          e.symm ⟨ρ a • (e (e.symm ⟨ρ b • (e v : E), _⟩) : E), _⟩
        simp only [map_mul, mul_smul, Homeomorph.apply_symm_apply] }
  have hact (γ : Rot p) (v : ball (0 : Fin n → ℝ) 1) :
      γ • v = e.symm ⟨ρ γ • (e v : E), hmem γ (e v)⟩ := rfl
  have : ContinuousConstSMul (Rot p) (ball (0 : Fin n → ℝ) 1) :=
    ⟨fun γ ↦ e.symm.continuous.comp (((continuous_const_smul (ρ γ)).comp
      (continuous_subtype_val.comp e.continuous)).subtype_mk _)⟩
  -- The `ℤ/p`-map to `W_p^{⊕n}`.
  let c : Fin p → Rot p := rotTo hp.two_le
  let F : ball (0 : Fin n → ℝ) 1 → Fin p → Fin n → ℝ := fun v j ↦
    ((c j • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) -
      (p : ℝ)⁻¹ • ∑ l, ((c l • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ)
  have hcont (γ : Rot p) :
      Continuous fun v : ball (0 : Fin n → ℝ) 1 ↦ ((γ • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) :=
    continuous_subtype_val.comp (continuous_const_smul γ)
  have hsumc : Continuous fun v : ball (0 : Fin n → ℝ) 1 ↦
      ∑ l, ((c l • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) :=
    continuous_finsetSum _ fun l _ ↦ hcont (c l)
  have hFc : Continuous F := continuous_pi fun j ↦ (hcont (c j)).sub (hsumc.const_smul ((p : ℝ)⁻¹))
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hFW (v : ball (0 : Fin n → ℝ) 1) : F v ∈ W p n := by
    change ∑ j, F v j = 0
    simp only [F, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, mul_inv_cancel₀ hp0, one_smul, sub_self]
  have hsum (σ : Rot p) (v : ball (0 : Fin n → ℝ) 1) :
      ∑ l, ((c l • σ • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) =
        ∑ l, ((c l • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) := by
    rw [← Equiv.sum_comp (σ : Equiv.Perm (Fin p)).symm
      (fun l ↦ ((c l • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [c, rotTo_symm_apply, mul_smul]
  have hFe (σ : Rot p) (v : ball (0 : Fin n → ℝ) 1) :
      F (σ • v) = tupAct (σ : Equiv.Perm (Fin p)) (F v) := by
    funext j
    simp only [tupAct, F, c, rotTo_symm_apply, mul_smul]
    rw [hsum]
  have hconn : TopologicalSpace.IsNConnected ((p - 1) * n - 1) (ball (0 : Fin n → ℝ) 1) := by
    have : ContractibleSpace (ball (0 : Fin n → ℝ) 1) :=
      (convex_ball (0 : Fin n → ℝ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact isConnBelow_succ_iff_isNConnected'.1
      (TopologicalSpace.IsConnBelow.of_contractibleSpace _)
  obtain ⟨v, hv⟩ := exists_eq_zero_of_cyclic_map hp hFc hFW hFe hconn
  -- A zero is fixed by the generator, so `h` fixes a point of the open cell.
  have hall (j : Fin p) : ((c j • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) =
      (p : ℝ)⁻¹ • ∑ l, ((c l • v : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) :=
    sub_eq_zero.1 (congrFun hv j)
  have hγ₀ : c ((γ₀ : Equiv.Perm (Fin p)).symm (finZero hp.two_le)) = γ₀ := by
    refine rot_eq_of_apply_eq hp.two_le
      (j := (γ₀ : Equiv.Perm (Fin p)).symm (finZero hp.two_le)) ?_
    rw [rotTo_apply, Equiv.apply_symm_apply]
  have hfix : γ₀ • v = v := by
    apply Subtype.ext
    rw [← hγ₀, hall, ← hall (finZero hp.two_le)]
    simp [c, rotTo_finZero]
  rw [hact] at hfix
  have hfix' := congrArg (fun w ↦ (e w : E)) hfix
  simp only [Homeomorph.apply_symm_apply, hρgen] at hfix'
  exact hh1 (hfree hfix')

end TopComb.CellAction
