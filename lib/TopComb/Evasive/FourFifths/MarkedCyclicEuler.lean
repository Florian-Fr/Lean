module

public import TopComb.Evasive.FourFifths.CyclicTopology
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Specialization of the cyclic fixed-point Euler equation to the five-block orbit partition. -/
noncomputable section
open Classical Set Finset TopComb TopComb.EvasiveProperties
open TopComb.Evasive.FiveBlocks
namespace TopComb.Evasive.FourFifths

theorem permEdge_smul (e : Equiv.Perm (Fin 5)) (a : E) :
    e • a = TopComb.potentialEdgeEquiv e a := by
  rw [TopComb.smul_eq_potentialEdgeEquiv]
  congr 1

theorem zpowers_edge_smul (e : Equiv.Perm (Fin 5)) (g : Subgroup.zpowers e) (a : E) :
    g • a = TopComb.potentialEdgeEquiv (g : Equiv.Perm (Fin 5)) a := by
  change (g : Equiv.Perm (Fin 5)) • a = _
  exact permEdge_smul _ _

theorem zpowers_nat (e : Equiv.Perm (Fin 5)) (g : Subgroup.zpowers e) :
    ∃ k : ℕ, e ^ k = (g : Equiv.Perm (Fin 5)) := by
  have h : (g : Equiv.Perm (Fin 5)) ∈ (Subgroup.zpowers e : Set (Equiv.Perm (Fin 5))) := g.property
  rw [← powers_eq_zpowers] at h
  exact (Submonoid.mem_powers_iff _ _).mp h

def relabelEdges (e : Equiv.Perm (Fin 5)) (H : Finset E) :=
  H.map (TopComb.potentialEdgeEquiv e).toEmbedding

theorem relabelEdges_mul (e f : Equiv.Perm (Fin 5)) (H : Finset E) :
    relabelEdges (e*f) H = relabelEdges e (relabelEdges f H) := by
  unfold relabelEdges
  rw [Finset.map_map]
  congr 1
  ext a
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  rw [← permEdge_smul,← permEdge_smul,← permEdge_smul,mul_smul]

theorem relabelEdges_pow_invariant {α : Type*} (u : Finset E → α)
    (e : Equiv.Perm (Fin 5)) (h : ∀ H, u (relabelEdges e H) = u H)
    (k : ℕ) (H : Finset E) : u (relabelEdges (e^k) H) = u H := by
  induction k with
  | zero =>
    simp only [pow_zero]
    congr
    ext a
    simp only [relabelEdges,Finset.mem_map,Equiv.toEmbedding_apply,←permEdge_smul,one_smul]
    exact ⟨fun ⟨b,hb,hba⟩=>hba ▸ hb,fun ha=>⟨a,ha,rfl⟩⟩
  | succ k ih => rw [pow_succ',relabelEdges_mul,h,ih]

theorem mem_unique_orbit {e : Equiv.Perm (Fin 5)} {O : Finset (Finset E)}
    (hO : orbitPerm e O) (a : E) :
    ∃! B : {B // B∈O}, a∈B.val := by
  have hu : a∈ O.biUnion id := by rw [hO.2.1]; simp
  obtain ⟨B,hB,ha⟩ := Finset.mem_biUnion.mp hu
  refine ⟨⟨B,hB⟩,ha,?_⟩
  intro C hC
  apply Subtype.ext
  by_contra hn
  exact (Finset.disjoint_left.mp (hO.2.2.1 C.val C.property B hB hn) hC) ha

def orbitIndex {e : Equiv.Perm (Fin 5)} {O : Finset (Finset E)}
    (hO : orbitPerm e O) (a : E) : {B // B∈O} :=
  (mem_unique_orbit hO a).choose

theorem orbitIndex_mem {e : Equiv.Perm (Fin 5)} {O : Finset (Finset E)}
    (hO : orbitPerm e O) (a : E) : a∈(orbitIndex hO a).val :=
  (mem_unique_orbit hO a).choose_spec.1

theorem orbitIndex_eq_of_mem {e : Equiv.Perm (Fin 5)} {O : Finset (Finset E)}
    (hO : orbitPerm e O) (a : E) (B : {B // B∈O}) (ha : a∈B.val) :
    orbitIndex hO a = B :=
  ((mem_unique_orbit hO a).choose_spec.2 B ha).symm

theorem orbitIndex_surj {e : Equiv.Perm (Fin 5)} {O : Finset (Finset E)}
    (hO : orbitPerm e O) : Function.Surjective (orbitIndex hO) := by
  intro B
  obtain ⟨a,ha⟩ := hO.1 B.val B.property
  exact ⟨a,orbitIndex_eq_of_mem hO a B ha⟩

theorem orbitIndex_orbit {e : Equiv.Perm (Fin 5)} {O : Finset (Finset E)}
    (hO : orbitPerm e O) (a b : E) :
    orbitIndex hO a = orbitIndex hO b ↔ ∃ g : Subgroup.zpowers e, g•a=b := by
  constructor
  · intro h
    let B := orbitIndex hO a
    have ha : a∈B.val := orbitIndex_mem hO a
    have hb : b∈B.val := by rw [show B=orbitIndex hO b from h]; exact orbitIndex_mem hO b
    obtain ⟨k,hk⟩ := hO.2.2.2.2 B.val B.property a ha b hb
    refine ⟨⟨e^k,?_⟩,?_⟩
    · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers e) k
    · rw [zpowers_edge_smul]
      exact hk
  · rintro ⟨g,hg⟩
    obtain ⟨k,hk⟩ := zpowers_nat e g
    let B := orbitIndex hO a
    have hB : relabelEdges e B.val = B.val := hO.2.2.2.1 B.val B.property
    have hpow : ∀ l : ℕ, relabelEdges (e^l) B.val = B.val := by
      intro l
      induction l with
      | zero =>
        ext x
        simp only [pow_zero,relabelEdges,Finset.mem_map,Equiv.toEmbedding_apply,←permEdge_smul,one_smul]
        exact ⟨fun ⟨y,hy,hyx⟩=>hyx ▸ hy,fun hx=>⟨x,hx,rfl⟩⟩
      | succ k ih => rw [pow_succ',relabelEdges_mul,ih,hB]
    have hb : b∈B.val := by
      rw [← hpow k]
      exact Finset.mem_map.mpr ⟨a,orbitIndex_mem hO a,by
        change potentialEdgeEquiv (e^k) a=b
        rw [hk,←zpowers_edge_smul]
        exact hg⟩
    exact (orbitIndex_eq_of_mem hO b B hb).symm

theorem orbitUnion_index {e : Equiv.Perm (Fin 5)} {O : Finset (Finset E)}
    (hO : orbitPerm e O) (T : Finset {B // B∈O}) :
    orbitUnion (orbitIndex hO) T =
      (T.map ⟨Subtype.val,Subtype.val_injective⟩).biUnion id := by
  ext a
  rw [mem_orbitUnion,Finset.mem_biUnion]
  constructor
  · intro ha
    exact ⟨(orbitIndex hO a).val,Finset.mem_map.mpr ⟨_,ha,rfl⟩,orbitIndex_mem hO a⟩
  · rintro ⟨B,hB,ha⟩
    obtain ⟨C,hC,hCB⟩ := Finset.mem_map.mp hB
    change C.val=B at hCB
    have hq : orbitIndex hO a = C :=
      orbitIndex_eq_of_mem hO a C (hCB.symm ▸ ha)
    exact hq ▸ hC

theorem markedOrbit_sum {O : Finset (Finset E)} (f : Finset (Finset E) → ℤ) :
    (∑ T : Finset {B // B∈O}, f (T.map ⟨Subtype.val,Subtype.val_injective⟩)) =
      ∑ J ∈ O.powerset, f J := by
  classical
  refine Finset.sum_bij (fun T _ => T.map ⟨Subtype.val,Subtype.val_injective⟩) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset]
    intro B hB
    obtain ⟨C,hC,hCB⟩ := Finset.mem_map.mp hB
    exact hCB ▸ C.property
  · intro T _ U _ h
    exact Finset.map_injective _ h
  · intro J hJ
    have hsub := Finset.mem_powerset.mp hJ
    let T : Finset {B // B∈O} := Finset.univ.filter (fun B=>B.val∈J)
    refine ⟨T,Finset.mem_univ _,?_⟩
    ext B
    simp only [Finset.mem_map,Function.Embedding.coeFn_mk,T,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨C,hC,hCB⟩=>hCB ▸ hC,fun hB=>⟨⟨B,hsub hB⟩,hB,rfl⟩⟩
  · intros; rfl

theorem rejection_lower (u : Finset E → Bool)
    (hm : ∀ H H', H⊆H' → u H = true → u H'=true) :
    IsLowerSet {H | u H=false} := by
  intro H H' hH hH'
  change u H = false at hH'
  change u H' = false
  cases h : u H'
  · rfl
  · have ht := hm _ _ hH h
    rw [hH'] at ht
    contradiction

theorem markedCyclicEuler {p : ℕ} [Fact p.Prime]
    (u : Finset E → Bool) (hm : ∀ H H', H⊆H' → u H = true → u H'=true)
    (h0 : u ∅ = false)
    (hD : Cech.IsModCohomologyDisk p
      (origK {H | u H=false} (rejection_lower u hm)).vertexComplex.Realization ∅ 0)
    (e : Equiv.Perm (Fin 5)) (O : Finset (Finset E))
    (hi : ∀ H, u (H.map (potentialEdgeEquiv e).toEmbedding) = u H)
    (hO : orbitPerm e O) :
    ∑ J ∈ O.powerset, (-1 : ℤ)^J.card * (if u (J.biUnion id) then 1 else 0) = 0 := by
  classical
  let A : Set (Finset E) := {H | u H=false}
  have hA : IsLowerSet A := rejection_lower u hm
  have hne : A.Nonempty := ⟨∅,h0⟩
  let G := Subgroup.zpowers e
  have hinv : ∀ g : G, ∀ S∈A, S.map ⟨(g•·),MulAction.injective g⟩∈A := by
    intro g S hS
    obtain ⟨k,hk⟩ := zpowers_nat e g
    have heq : S.map ⟨(g•·),MulAction.injective g⟩ = relabelEdges (e^k) S := by
      unfold relabelEdges
      congr 1
      apply Function.Embedding.ext
      intro a
      change g•a = potentialEdgeEquiv (e^k) a
      rw [hk,zpowers_edge_smul]
    rw [heq]
    change u (relabelEdges (e^k) S) = false
    rw [relabelEdges_pow_invariant u e hi]
    exact hS
  have hs := cyclicEuler (G:=G) A hA hne hD hinv (orbitIndex hO)
    (orbitIndex_surj hO) (orbitIndex_orbit hO)
  rw [Finset.sum_filter] at hs
  have hsr : ∑ T : Finset {B // B∈O},
      (if u ((T.map ⟨Subtype.val,Subtype.val_injective⟩).biUnion id) = false
       then (-1:ℤ)^(T.map ⟨Subtype.val,Subtype.val_injective⟩).card else 0) = 0 := by
    simpa only [A,Set.mem_ofPred_eq,orbitUnion_index hO,Finset.card_map] using hs
  rw [markedOrbit_sum (fun J => if u (J.biUnion id)=false then (-1:ℤ)^J.card else 0)] at hsr
  have hneO : O.Nonempty := ⟨(orbitIndex hO (edgeOf 0)).val,(orbitIndex hO (edgeOf 0)).property⟩
  have htotal := Finset.sum_powerset_neg_one_pow_card_of_nonempty hneO
  have hsum : ∑ J ∈ O.powerset, (-1 : ℤ)^J.card =
      (∑ J ∈ O.powerset, if u (J.biUnion id)=false then (-1:ℤ)^J.card else 0) +
      (∑ J ∈ O.powerset, (-1 : ℤ)^J.card * (if u (J.biUnion id) then 1 else 0)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J _
    cases u (J.biUnion id) <;> simp
  linarith

end TopComb.Evasive.FourFifths

/-- info: 'TopComb.Evasive.FourFifths.permEdge_smul' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.permEdge_smul
/-- info: 'TopComb.Evasive.FourFifths.zpowers_edge_smul' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.zpowers_edge_smul
/-- info: 'TopComb.Evasive.FourFifths.zpowers_nat' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.zpowers_nat
/-- info: 'TopComb.Evasive.FourFifths.relabelEdges_mul' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.relabelEdges_mul
/-- info: 'TopComb.Evasive.FourFifths.relabelEdges_pow_invariant' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.relabelEdges_pow_invariant
/-- info: 'TopComb.Evasive.FourFifths.mem_unique_orbit' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.mem_unique_orbit
/-- info: 'TopComb.Evasive.FourFifths.orbitIndex_surj' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbitIndex_surj
/-- info: 'TopComb.Evasive.FourFifths.orbitIndex_orbit' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbitIndex_orbit
/-- info: 'TopComb.Evasive.FourFifths.orbitUnion_index' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbitUnion_index
/-- info: 'TopComb.Evasive.FourFifths.markedOrbit_sum' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.markedOrbit_sum
/-- info: 'TopComb.Evasive.FourFifths.rejection_lower' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.rejection_lower
/-- info: 'TopComb.Evasive.FourFifths.markedCyclicEuler' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.markedCyclicEuler
