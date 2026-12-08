module

public import TopologicalFLM.SpecialUnitaryBlocks

/-! The unitary bounds only need one operation on a degree-three class
at each rank `2^a+1`. Block restriction detects the same operation in
larger ranks, and the determinant retraction compares both groups. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open CategoryTheory TauCeti ContinuousMap Postnikov
attribute [local instance 1500] ModuleCat.instLinear

/-- A natural mod-two cohomology operation with source degree three. -/
structure DegreeThreeOperation (d : ℕ) where
  eval (X : Type) [TopologicalSpace X] : Class X (ZMod 2) 3 → Class X (ZMod 2) d
  natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (x : Class Y (ZMod 2) 3) :
    pull f _ _ (eval Y x) = eval X (pull f _ _ x)

namespace DegreeThreeOperation
variable {d : ℕ} (θ : DegreeThreeOperation d)

/-- The operation takes a nonzero value on this space. -/
def Detected (X : Type) [TopologicalSpace X] := ∃ x, θ.eval X x ≠ 0

private theorem detected_iff_of_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (sur : Function.Surjective (pull f (co (ZMod 2)) 3))
    (inj : Function.Injective (pull f (co (ZMod 2)) d)) : θ.Detected X ↔ θ.Detected Y := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := sur x
    exact ⟨y,fun h => hx (by rw [←θ.natural,h,map_zero])⟩
  · rintro ⟨y,hy⟩
    refine ⟨pull f _ _ y,fun h => hy (inj ?_)⟩
    rwa [θ.natural,map_zero]

/-- On $SU(m)$ with $m≥2$, block restriction detects any such operation in
output degree at most $2m$, including the endpoint of the stable range. -/
theorem special_unitary_block_test {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ 2*m) :
    θ.Detected (SU m) ↔ θ.Detected (SU n) := by
  let r := n-m
  have e : r+m=n := by dsimp [r]; omega
  rw [←e]
  let f := specialUnitaryBlockMap r m
  have : IsIso (pull f (co (ZMod 2)) 3) := special_unitary_block_cohomology r m 3 (by omega) _
  exact θ.detected_iff_of_pull f ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    ((ModuleCat.mono_iff_injective _).mp ((special_unitary_blocks_connected r m (by omega)).mono_singularCohomologyMap ℤ ℤ _ hd))

/-- Degree-three operations detect exactly the same output degrees on the
unitary and special unitary groups, with no upper restriction on the degree. -/
theorem unitary_iff_special {n : ℕ} (hn : 0<n) : θ.Detected (Unitary n) ↔ θ.Detected (SU n) := by
  let i : Fin n := ⟨0,hn⟩
  let f := specialUnitaryRetraction i
  apply θ.detected_iff_of_pull f (unitary_degree_three_from_special i _)
  have sec : f.comp (suInclusion n) = ContinuousMap.id _ := ContinuousMap.ext (specialPart_inclusion i)
  intro x y h
  have same := congrArg (pull (suInclusion n) (co (ZMod 2)) d) h
  rw [←pull_comp,←pull_comp,sec] at same
  simpa [pull] using same

private theorem vertices {V X : Type} [Fintype V] [TopologicalSpace X] (K : AbstractSimplicialComplex V)
    (hd : 0<d) (h : θ.Detected X) (e : HomotopyEquiv K.Realization X) : Estimates 3 d (Fintype.card V) := by
  obtain ⟨a,ha⟩ := h
  have he := pull_ne e ha
  have hN := nodes K hd he
  rw [θ.natural] at he
  exact natural_operation K hN (fun _ : Unit => co (ZMod 2)) (co (ZMod 2)) (fun _ => 3) (fun _ => le_rfl)
    (fun Z _ _ v => θ.eval Z (v ())) (fun _ _ _ _ _ _ f v => θ.natural f (v ())) (fun _ => pull e.toFun _ _ a) he

/-- For rank $n$, it suffices to test a single operation on $SU(2^a+1)$
with $a=⌊\log_2(n-1)⌋$. Both groups then have the stronger degree
$2^{a+1}+1$ estimate, and hence the rank-dependent estimate of the paper. -/
theorem dyadic_unitary_vertices {n : ℕ} (hn : 2≤n)
    (θ : DegreeThreeOperation (degree (seq (Nat.log 2 (n-1)))))
    (test : θ.Detected (SU (seq (Nat.log 2 (n-1)))))
    {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) :
    let bounds := Estimates 3 (degree (seq (Nat.log 2 (n-1)))) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V)
    (HomotopyEquiv K.Realization (SU n) → bounds) ∧ (HomotopyEquiv K.Realization (Unitary n) → bounds) := by
  let m := seq (Nat.log 2 (n-1))
  have hm : 2≤m := seq_ge _
  have hsu : θ.Detected (SU n) := (θ.special_unitary_block_test hm (seq_log_le hn) (Nat.sub_le ..)).mp test
  have hu := (θ.unitary_iff_special (n := n) (by omega)).mpr hsu
  have hnd : n ≤ degree m := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1<2) (n-1)
    rw [pow_succ] at h
    dsimp [degree,m,seq]; omega
  have both {X : Type} [TopologicalSpace X] (h : θ.Detected X) (e : HomotopyEquiv K.Realization X) :
      Estimates 3 (degree m) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V) := by
    have b := θ.vertices K (show 0<degree m by omega) h e
    have hd : (n : ℝ) ≤ (degree m : ℕ) := by exact_mod_cast hnd
    exact And.intro b (show Estimates 3 n (Fintype.card V) from ⟨hd.trans b.1,
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd (constant_pos 3).le))).trans b.2⟩)
  exact ⟨both hsu,both hu⟩

/-- At the first rank the identity operation passes the test on the three-sphere. -/
theorem dyadic_base : ∃ θ : DegreeThreeOperation (degree (seq 0)), θ.Detected (SU (seq 0)) := by
  let θ : DegreeThreeOperation 3 := ⟨fun _ _ x => x,fun _ _ => rfl⟩
  obtain ⟨e⟩ := special_unitary_degree_three 2 (by decide) (co (ZMod 2))
  exact ⟨θ,e.symm 1,(map_ne_zero_iff e.symm e.symm.injective).mpr one_ne_zero⟩

end DegreeThreeOperation

/-- The classical Wu calculation restricted to a single special unitary
rank supplies exactly the operation required by the dyadic test. -/
theorem Wu.dyadic_rank_test (a : ℕ) (w : Wu (SU (seq a)) (seq a)) :
    ∃ θ : DegreeThreeOperation (degree (seq a)), θ.Detected (SU (seq a)) := by
  let θ : DegreeThreeOperation (degree (seq a)) :=
    ⟨fun Y _ z => w.iterate Y z a,fun f z => w.iterate_map f z a⟩
  refine ⟨θ,w.x (seq 0),?_⟩
  change w.iterate _ (w.x _) a ≠ 0
  rw [w.iterate_eq a le_rfl]
  exact w.nonzero _ (seq_ge a) le_rfl

end TopologicalFLM.Geometry
