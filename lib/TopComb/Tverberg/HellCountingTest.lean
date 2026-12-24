module

public import TopComb.Tverberg.ManyPartitions
public import TopComb.Volovikov.Representation

@[expose] public section

/-!
# The test map for Hell's counting theorem

Use the reduced regular representation of a finite elementary abelian group to obtain the
coincidence of all test entries on a sufficiently connected configuration space. The weights
and the extension across zero weights are those of `TopComb.PFoldPoints`.
-/

noncomputable section

open Finset TopologicalSpace

namespace TopComb.HellCounting

variable {G : Type} [CommGroup G] {q d : ℕ}

/-- Permutation of the coordinates induced by left multiplication. -/
def transPerm (e : Fin q ≃ G) : G →* Equiv.Perm (Fin q) where
  toFun g := (e.trans (Equiv.mulLeft g)).trans e.symm
  map_one' := by ext i; simp
  map_mul' g h := by ext i; simp [Equiv.Perm.mul_apply]

/-- The reduced regular representation in each of the `D` components. -/
def regRep (e : Fin q ≃ G) (D : ℕ) : Representation ℝ G (Wsub q D) where
  toFun g :=
    { toFun := fun y => ⟨tupAct (transPerm e g) y.1,
        mem_Wsub.mpr (tupAct_mem_W _ (mem_Wsub.mp y.2))⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  map_one' := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change tupAct (transPerm e 1) y.1 = y.1
    rw [map_one, tupAct_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change tupAct (transPerm e (g * h)) y.1 = tupAct (transPerm e g) (tupAct (transPerm e h) y.1)
    rw [map_mul, tupAct_mul]

theorem regRep_fixed (e : Fin q ≃ G) (D : ℕ) (y : Wsub q D)
    (h : ∀ g, regRep e D g y = y) : y = 0 := by
  apply Subtype.ext
  change y.1 = 0
  rw [← pr_of_mem_W (mem_Wsub.mp y.2), pr_eq_zero_iff]
  intro i j
  have he := congrFun (congrArg Subtype.val (h (e j * (e i)⁻¹))) j
  change y.1 (e.symm ((e j * (e i)⁻¹)⁻¹ * e j)) = y.1 j at he
  simpa [mul_assoc] using he

variable {p : ℕ} [Fact p.Prime] [Fintype G]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Agreement of equivariant test entries by Volovikov's representation theorem. -/
theorem exists_all_eq (hexp : ∀ g : G, g ^ p = 1) (hq : Fintype.card G = q) (hq₂ : 2 ≤ q)
    (hX : IsConnBelow ((d + 1) * (q - 1)) X)
    (F : X → G → EuclideanSpace ℝ (Fin (d + 1))) (hF : ∀ i, Continuous fun x => F x i)
    (heq : ∀ (g : G) x i, F (g • x) i = F x (g⁻¹ * i)) : ∃ x, ∀ i, F x i = F x 1 := by
  let e : Fin q ≃ G := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hq])
  let Y : X → Fin q → Fin (d + 1) → ℝ := fun x i => WithLp.ofLp (F x (e i))
  have hY : Continuous Y := continuous_pi fun i => (PiLp.continuous_ofLp 2 _).comp (hF (e i))
  have hequiv (g : G) (x : X) : Y (g • x) = tupAct (transPerm e g) (Y x) := by
    funext i
    change WithLp.ofLp (F (g • x) (e i)) = WithLp.ofLp (F x (e (e.symm (g⁻¹ * e i))))
    rw [heq, e.apply_symm_apply]
  let Φ : X → Wsub q (d + 1) := fun x => ⟨pr (Y x), mem_Wsub.mpr (pr_mem_W _)⟩
  have hΦ : Continuous Φ := (continuous_pr.comp hY).subtype_mk _
  have hΦe (g : G) (x : X) : Φ (g • x) = regRep e (d + 1) g (Φ x) := by
    apply Subtype.ext
    change pr (Y (g • x)) = tupAct (transPerm e g) (pr (Y x))
    rw [hequiv, pr_tupAct]
  have hc : IsNConnected (Module.finrank ℝ (Wsub q (d + 1)) - 1) X := by
    have hpos : 1 ≤ (d + 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
    rw [finrank_Wsub (by omega), Nat.mul_comm, ← isConnBelow_succ_iff_isNConnected,
      Nat.sub_add_cancel hpos]
    exact hX
  obtain ⟨x, hx⟩ := exists_eq_zero_of_representation (fun g h => mul_comm g h) hexp
    (regRep e (d + 1)) (regRep_fixed e _) hc hΦ hΦe
  have h0 : pr (Y x) = 0 := congrArg Subtype.val hx
  refine ⟨x, fun i => WithLp.ofLp_injective 2 ?_⟩
  simpa only [Y, e.apply_symm_apply] using pr_eq_zero_iff.mp h0 (e.symm i) (e.symm 1)

open PFoldPoints (wt testCoord continuous_testCoord wt_eq_of_testCoord_eq eq_of_testCoord_eq)

/-- Coincidence of the normalized images, with strictly positive weights. -/
theorem exists_testCoord_eq {V : Type} [Fintype V]
    (hexp : ∀ g : G, g ^ p = 1) (hq : Fintype.card G = q) (hq₂ : 2 ≤ q)
    (hX : IsConnBelow ((d + 1) * (q - 1)) X)
    (z : X → G → V → ℝ) (hz : ∀ i, Continuous fun x => z x i)
    (hnn : ∀ x i v, 0 ≤ z x i v) (hsum : ∀ x, ∑ i, wt (z x i) = 1)
    (hsmul : ∀ (k : G) x i, z (k • x) i = z x (k⁻¹ * i))
    {S : Set (V → ℝ)} (hS : IsCompact S)
    (hSz : ∀ x i, 0 < wt (z x i) → (wt (z x i))⁻¹ • z x i ∈ S)
    {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f S) :
    ∃ x, ∀ i, 0 < wt (z x i) ∧ f ((wt (z x i))⁻¹ • z x i) = f ((wt (z x 1))⁻¹ • z x 1) := by
  obtain ⟨x, hall⟩ := exists_all_eq hexp hq hq₂ hX (fun x i => testCoord f (z x i))
    (fun i => continuous_testCoord (hz i) (fun x v => hnn x i v) hS (fun x => hSz x i) hf)
    (fun g x i => congrArg (testCoord f) (hsmul g x i))
  have hw (i) : wt (z x i) = wt (z x 1) := wt_eq_of_testCoord_eq (hall i)
  have hpos : 0 < wt (z x 1) := by
    have h1 : ∑ i, wt (z x i) = ∑ _i : G, wt (z x 1) := sum_congr rfl fun i _ => hw i
    rw [hsum, sum_const, card_univ, nsmul_eq_mul] at h1
    rcases (show 0 ≤ wt (z x 1) from sum_nonneg fun v _ => hnn x 1 v).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at h1
      exact absurd h1 one_ne_zero
  exact ⟨x, fun i => ⟨(hw i).symm ▸ hpos, eq_of_testCoord_eq (hall i) ((hw i).symm ▸ hpos)⟩⟩

end TopComb.HellCounting
