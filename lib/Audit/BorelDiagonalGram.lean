import TopComb.BorelDiagonal.Periodic.Cochains
import TopComb.BorelDiagonal.Periodic.Lift
import TopComb.BorelDiagonal.Periodic.Descent
import TopComb.BorelDiagonal.Periodic.Fundamental
import TopComb.BorelDiagonal.Periodic.Columns
import TopComb.BorelDiagonal.LocalDual
import TopComb.BorelDiagonal.LinkBridge
import TopComb.BorelDiagonal.ColumnExact
import TopComb.BorelDiagonal.SetChainBridge
import TopComb.BorelDiagonal.StandardLinks
import TopComb.BorelDiagonal.GradedDiagonal
import TopComb.BorelDiagonal.PairCertificate
import TopComb.BorelDiagonal.BlockJoinCertificate
import TopComb.BorelDiagonal.Gram.Alternation
import TopComb.BorelDiagonal.Gram.Descent
import TopComb.BorelDiagonal.Gram.AltGrade
import TopComb.BorelDiagonal.Gram.Homotopy
import TopComb.BorelDiagonal.Gram.Pairing
import TopComb.BorelDiagonal.Gram.Cone
import TopComb.BorelDiagonal.Gram.Projected
import TopComb.BorelDiagonal.Gram.Normalized
import TopComb.BorelDiagonal.Gram.TopCount
import TopComb.BorelDiagonal.Gram.AltPartition
import TopComb.BorelDiagonal.Gram.Euler
import TopComb.BorelDiagonal.Gram.Endpoint
import TopComb.BorelDiagonal.Gram.Manifold
import TopComb.BorelDiagonal.Gram.Clique
import TopComb.BorelDiagonal.Gram.Marked
import TopComb.BorelDiagonal.JoinGram.Projection
import TopComb.BorelDiagonal.JoinGram.Certificate
import TopComb.BorelDiagonal.JoinGram.Parity
import TopComb.BorelDiagonal.JoinGram.Explicit
import TopComb.BorelDiagonal.JoinGram.Root
import TopComb.BorelDiagonal.JoinGram.Standard
import TopComb.BorelDiagonal.JoinGram.Octahedron
import TopComb.BorelDiagonal.JoinGram.Target
import TopComb.BorelDiagonal.JoinGram.Enumeration
import TopComb.BorelDiagonal.Robust.Basis
import TopComb.BorelDiagonal.Robust.Adapter

/-! Public statements and their transitive axioms. -/

/--
info: 'TopComb.BorelDiagonal.relative_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.relative_norm

/--
info: 'TopComb.BorelDiagonal.sum_self_zmod2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.sum_self_zmod2

/--
info: 'TopComb.BorelDiagonal.erase_partition_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.erase_partition_left

/--
info: 'TopComb.BorelDiagonal.halfEval_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.halfEval_delta

/--
info: 'TopComb.BorelDiagonal.splitEval_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.splitEval_insert

/--
info: 'TopComb.BorelDiagonal.splitEval_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.splitEval_iterate

/--
info: 'TopComb.BorelDiagonal.splitEval_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.splitEval_zero

/--
info: 'TopComb.BorelDiagonal.fixed_zero_of_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.fixed_zero_of_periodic

/--
info: 'TopComb.BorelDiagonal.chainBd_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.chainBd_e

/--
info: 'TopComb.BorelDiagonal.linEval_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.linEval_e

/--
info: 'TopComb.BorelDiagonal.linEval_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.linEval_expand

/--
info: 'TopComb.BorelDiagonal.linEval_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.linEval_delta

/--
info: 'TopComb.BorelDiagonal.linEval_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.linEval_norm

/--
info: 'TopComb.BorelDiagonal.linEval_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.linEval_zero_of

/--
info: 'TopComb.BorelDiagonal.delta_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.delta_pullback

/--
info: 'TopComb.BorelDiagonal.norm_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.norm_pullback

/--
info: 'TopComb.BorelDiagonal.pullback_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.pullback_relative

/--
info: 'TopComb.BorelDiagonal.pullback_eq_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.pullback_eq_on

/--
info: 'TopComb.BorelDiagonal.pullback_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.pullback_periodic

/--
info: 'TopComb.BorelDiagonal.linEval_fixed_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.linEval_fixed_odd

/--
info: 'TopComb.BorelDiagonal.no_full_simplex_of_diagonalData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.no_full_simplex_of_diagonalData

/--
info: 'TopComb.BorelDiagonal.delta_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.delta_delta

/--
info: 'TopComb.BorelDiagonal.delta_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.delta_norm

/--
info: 'TopComb.BorelDiagonal.norm_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.norm_norm

/--
info: 'TopComb.BorelDiagonal.extend_periodic_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.extend_periodic_lift

/--
info: 'TopComb.BorelDiagonal.commonTrace_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.commonTrace_delta

/--
info: 'TopComb.BorelDiagonal.splitEval_partialLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.splitEval_partialLift

/--
info: 'TopComb.BorelDiagonal.lift_of_localTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.lift_of_localTrace

/--
info: 'TopComb.BorelDiagonal.horiz_horiz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.horiz_horiz

/--
info: 'TopComb.BorelDiagonal.horiz_vert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.horiz_vert

/--
info: 'TopComb.BorelDiagonal.trace_descend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.trace_descend

/--
info: 'TopComb.BorelDiagonal.descent_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.descent_step

/--
info: 'TopComb.BorelDiagonal.descent_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.descent_below

/--
info: 'TopComb.BorelDiagonal.topTrace_horiz_fundamental' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.topTrace_horiz_fundamental

/--
info: 'TopComb.BorelDiagonal.fundamental_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.fundamental_descent

/--
info: 'TopComb.BorelDiagonal.fundamental_symmetric_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.fundamental_symmetric_descent

/--
info: 'TopComb.BorelDiagonal.ordinary_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.ordinary_diagonal

/--
info: 'TopComb.BorelDiagonal.contract_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.contract_homotopy

/--
info: 'TopComb.BorelDiagonal.layers_horiz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.layers_horiz

/--
info: 'TopComb.BorelDiagonal.lift_to_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.lift_to_columns

/--
info: 'TopComb.BorelDiagonal.relative_exact_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.relative_exact_positive

/--
info: 'TopComb.BorelDiagonal.diagonal_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.diagonal_of_columns

/--
info: 'TopComb.BorelDiagonal.no_full_simplex_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.no_full_simplex_of_columns

/--
info: 'TopComb.BorelDiagonal.localProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.localProj_apply

/--
info: 'TopComb.BorelDiagonal.eval_localBd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.eval_localBd

/--
info: 'TopComb.BorelDiagonal.factor_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.factor_linear

/--
info: 'TopComb.BorelDiagonal.localCohomology_of_homology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.localCohomology_of_homology

/--
info: 'TopComb.BorelDiagonal.oneTrace_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.oneTrace_delta_zero

/--
info: 'TopComb.BorelDiagonal.localBd_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.localBd_e

/--
info: 'TopComb.BorelDiagonal.strip_localBd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.strip_localBd

/--
info: 'TopComb.BorelDiagonal.join_linkBd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.join_linkBd

/--
info: 'TopComb.BorelDiagonal.strip_localTopCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.strip_localTopCycle

/--
info: 'TopComb.BorelDiagonal.localHomology_of_links' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.localHomology_of_links

/--
info: 'TopComb.BorelDiagonal.pureFaces_of_links' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.pureFaces_of_links

/--
info: 'TopComb.BorelDiagonal.evenRidges_of_links' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.evenRidges_of_links

/--
info: 'TopComb.BorelDiagonal.LocalProduct.global_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.LocalProduct.global_exact

/--
info: 'TopComb.BorelDiagonal.LocalProduct.linear_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.LocalProduct.linear_contraction

/--
info: 'TopComb.BorelDiagonal.LocalProduct.tensor_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.LocalProduct.tensor_exact

/--
info: 'TopComb.BorelDiagonal.LocalProduct.primitive_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.LocalProduct.primitive_degree

/--
info: 'TopComb.BorelDiagonal.LocalProduct.columnExact_of_localCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.LocalProduct.columnExact_of_localCohomology

/--
info: 'TopComb.BorelDiagonal.LocalProduct.columnExact_of_localHomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.LocalProduct.columnExact_of_localHomology

/--
info: 'TopComb.BorelDiagonal.LocalProduct.no_full_simplex_of_localHomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.LocalProduct.no_full_simplex_of_localHomology

/--
info: 'TopComb.BorelDiagonal.chainBd_eq_setChain_bd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.chainBd_eq_setChain_bd

/--
info: 'TopComb.BorelDiagonal.chainBd_aug' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.chainBd_aug

/--
info: 'TopComb.BorelDiagonal.augmentedVertices_of_setChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.augmentedVertices_of_setChain

/--
info: 'TopComb.BorelDiagonal.source_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.source_labels

/--
info: 'TopComb.BorelDiagonal.no_full_simplex_setChain_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.no_full_simplex_setChain_of_columns

/--
info: 'TopComb.BorelDiagonal.ridge_card_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.ridge_card_two

/--
info: 'TopComb.BorelDiagonal.localTopCycle_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.localTopCycle_closed

/--
info: 'TopComb.BorelDiagonal.linkSphereHomology_of_homologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.linkSphereHomology_of_homologySphere

/--
info: 'TopComb.BorelDiagonal.linkHomologySphere_iff_setChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.linkHomologySphere_iff_setChain

/--
info: 'TopComb.BorelDiagonal.diagonal_dim_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.diagonal_dim_zero

/--
info: 'TopComb.BorelDiagonal.diagonal_of_homologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.diagonal_of_homologySphere

/--
info: 'TopComb.BorelDiagonal.no_full_simplex_homology_manifold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.no_full_simplex_homology_manifold

/--
info: 'TopComb.BorelDiagonal.forbidden_simplex_homology_manifold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.forbidden_simplex_homology_manifold

/--
info: 'TopComb.BorelDiagonal.diagonal_of_columns_graded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.diagonal_of_columns_graded

/--
info: 'TopComb.BorelDiagonal.diagonal_of_homologySphere_graded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.diagonal_of_homologySphere_graded

/--
info: 'TopComb.BorelDiagonal.Pair.pBd_bd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.pBd_bd

/--
info: 'TopComb.BorelDiagonal.Pair.pNorm_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.pNorm_norm

/--
info: 'TopComb.BorelDiagonal.Pair.pCone_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.pCone_contract

/--
info: 'TopComb.BorelDiagonal.Pair.comparisonY_bd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.comparisonY_bd

/--
info: 'TopComb.BorelDiagonal.Pair.cone_certificate_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.cone_certificate_obstruction

/--
info: 'TopComb.BorelDiagonal.Pair.pullback_diagonal_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.pullback_diagonal_on

/--
info: 'TopComb.BorelDiagonal.Pair.no_map_cone_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.no_map_cone_certificate

/--
info: 'TopComb.BorelDiagonal.Pair.pBd_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.pBd_join

/--
info: 'TopComb.BorelDiagonal.Pair.pJoin_deleted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.pJoin_deleted

/--
info: 'TopComb.BorelDiagonal.Pair.join_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.join_certificate

/--
info: 'TopComb.BorelDiagonal.Pair.triple_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.triple_certificate

/--
info: 'TopComb.BorelDiagonal.Pair.block_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.block_certificate

/--
info: 'TopComb.BorelDiagonal.Pair.blockJoin_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.blockJoin_cone

/--
info: 'TopComb.BorelDiagonal.Pair.no_map_block_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.no_map_block_certificate

/--
info: 'TopComb.BorelDiagonal.Pair.forbidden_near_half_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.forbidden_near_half_blocks

/--
info: 'TopComb.BorelDiagonal.Pair.forbidden_triple_simplex_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Pair.forbidden_triple_simplex_join

/--
info: 'TopComb.BorelDiagonal.Alternation.alt_erase_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Alternation.alt_erase_sum

/--
info: 'TopComb.BorelDiagonal.Alternation.altPair_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Alternation.altPair_delta

/--
info: 'TopComb.BorelDiagonal.Gram.periodic_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.periodic_descent

/--
info: 'TopComb.BorelDiagonal.Gram.norm_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.norm_half

/--
info: 'TopComb.BorelDiagonal.Gram.altGrade_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.altGrade_delta

/--
info: 'TopComb.BorelDiagonal.Gram.altGrade_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.altGrade_empty

/--
info: 'TopComb.BorelDiagonal.Gram.altGrade_zero_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.altGrade_zero_norm

/--
info: 'TopComb.BorelDiagonal.Gram.homotopy_K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.homotopy_K

/--
info: 'TopComb.BorelDiagonal.Gram.homotopy_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.homotopy_L

/--
info: 'TopComb.BorelDiagonal.Gram.homPrimitive_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.homPrimitive_zero

/--
info: 'TopComb.BorelDiagonal.Gram.homPrimitive_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.homPrimitive_succ

/--
info: 'TopComb.BorelDiagonal.Gram.chainBd_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.chainBd_sq

/--
info: 'TopComb.BorelDiagonal.Gram.pairing_cycles_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.pairing_cycles_symm

/--
info: 'TopComb.BorelDiagonal.Gram.pairing_boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.pairing_boundary_zero

/--
info: 'TopComb.BorelDiagonal.Gram.pairing_disjoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.pairing_disjoint_zero

/--
info: 'TopComb.BorelDiagonal.Gram.homPair_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.homPair_exists

/--
info: 'TopComb.BorelDiagonal.Gram.gram_rank_le_homology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.gram_rank_le_homology

/--
info: 'TopComb.BorelDiagonal.Gram.cone_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.cone_contract

/--
info: 'TopComb.BorelDiagonal.Gram.coneProjection_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.coneProjection_homotopy

/--
info: 'TopComb.BorelDiagonal.Gram.coneProjection_chainMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.coneProjection_chainMap

/--
info: 'TopComb.BorelDiagonal.Gram.skeleton_projection_grade' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.skeleton_projection_grade

/--
info: 'TopComb.BorelDiagonal.Gram.coneProjection_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.coneProjection_lower

/--
info: 'TopComb.BorelDiagonal.Gram.coneProjection_top_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.coneProjection_top_cycle

/--
info: 'TopComb.BorelDiagonal.Gram.projected_sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.projected_sparse

/--
info: 'TopComb.BorelDiagonal.Gram.mixed_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.mixed_closed

/--
info: 'TopComb.BorelDiagonal.Gram.projected_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.projected_mixed

/--
info: 'TopComb.BorelDiagonal.Gram.projected_top_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.projected_top_period

/--
info: 'TopComb.BorelDiagonal.Gram.conePrimitive_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.conePrimitive_step

/--
info: 'TopComb.BorelDiagonal.Gram.corrected_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.corrected_step

/--
info: 'TopComb.BorelDiagonal.Gram.projection_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.projection_parity

/--
info: 'TopComb.BorelDiagonal.Gram.sumTop_delta_reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.sumTop_delta_reduce

/--
info: 'TopComb.BorelDiagonal.Gram.sum_top_erase_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.sum_top_erase_zero

/--
info: 'TopComb.BorelDiagonal.Gram.sumTop_delta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.sumTop_delta_zero

/--
info: 'TopComb.BorelDiagonal.Gram.alternate_list_alt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.alternate_list_alt

/--
info: 'TopComb.BorelDiagonal.Gram.altPair_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.altPair_partition

/--
info: 'TopComb.BorelDiagonal.Gram.sumTop_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.sumTop_norm

/--
info: 'TopComb.BorelDiagonal.Gram.each_union_alt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.each_union_alt

/--
info: 'TopComb.BorelDiagonal.Gram.sumTop_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.sumTop_euler

/--
info: 'TopComb.BorelDiagonal.Gram.complete_skeleton_projected_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.complete_skeleton_projected_parity

/--
info: 'TopComb.BorelDiagonal.Gram.pullback_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.pullback_lift

/--
info: 'TopComb.BorelDiagonal.Gram.pullback_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.pullback_diag

/--
info: 'TopComb.BorelDiagonal.Gram.map_actual_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.map_actual_cycle

/--
info: 'TopComb.BorelDiagonal.Gram.linEval_pullback_chains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.linEval_pullback_chains

/--
info: 'TopComb.BorelDiagonal.Gram.projection_top_anchor_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.projection_top_anchor_boundary

/--
info: 'TopComb.BorelDiagonal.Gram.sumTop_anchored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.sumTop_anchored

/--
info: 'TopComb.BorelDiagonal.Gram.complete_skeleton_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.complete_skeleton_C2

/--
info: 'TopComb.BorelDiagonal.Gram.finite_homology_manifold_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.finite_homology_manifold_gram

/--
info: 'TopComb.BorelDiagonal.Gram.clique_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.clique_C2

/--
info: 'TopComb.BorelDiagonal.Gram.anchored_marked_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.anchored_marked_sum

/--
info: 'TopComb.BorelDiagonal.Gram.marked_partition_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.marked_partition_sum

/--
info: 'TopComb.BorelDiagonal.Gram.complete_marked_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.Gram.complete_marked_C2

/--
info: 'TopComb.BorelDiagonal.JoinGram.blockP_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.blockP_missing

/--
info: 'TopComb.BorelDiagonal.JoinGram.blockH_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.blockH_shift

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinP_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinP_homotopy

/--
info: 'TopComb.BorelDiagonal.JoinGram.join_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.join_shift

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinP_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinP_below

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinP_top_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinP_top_cycle

/--
info: 'TopComb.BorelDiagonal.JoinGram.rooted_triple_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.rooted_triple_certificate

/--
info: 'TopComb.BorelDiagonal.JoinGram.rooted_block_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.rooted_block_certificate

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinH_empty_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinH_empty_root

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinH_root_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinH_root_zero

/--
info: 'TopComb.BorelDiagonal.JoinGram.join_pullback_zero_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.join_pullback_zero_below

/--
info: 'TopComb.BorelDiagonal.JoinGram.join_projected_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.join_projected_parity

/--
info: 'TopComb.BorelDiagonal.JoinGram.triple_join_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.triple_join_parity

/--
info: 'TopComb.BorelDiagonal.JoinGram.Triple.cert_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.Triple.cert_valid

/--
info: 'TopComb.BorelDiagonal.JoinGram.explicitCert_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.explicitCert_valid

/--
info: 'TopComb.BorelDiagonal.JoinGram.explicitCert_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.explicitCert_top

/--
info: 'TopComb.BorelDiagonal.JoinGram.triple_explicit_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.triple_explicit_parity

/--
info: 'TopComb.BorelDiagonal.JoinGram.blockP_present' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.blockP_present

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinP_kills_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinP_kills_root

/--
info: 'TopComb.BorelDiagonal.JoinGram.standardHalf_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.standardHalf_support

/--
info: 'TopComb.BorelDiagonal.JoinGram.explicit_standard_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.explicit_standard_difference

/--
info: 'TopComb.BorelDiagonal.JoinGram.pEval_rootBad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.pEval_rootBad

/--
info: 'TopComb.BorelDiagonal.JoinGram.triple_standard_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.triple_standard_parity

/--
info: 'TopComb.BorelDiagonal.JoinGram.blockP_insert_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.blockP_insert_comm

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinP_insert_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinP_insert_on

/--
info: 'TopComb.BorelDiagonal.JoinGram.topFace_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.topFace_actual

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinP_octahedral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinP_octahedral

/--
info: 'TopComb.BorelDiagonal.JoinGram.triple_join_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.triple_join_C2

/--
info: 'TopComb.BorelDiagonal.JoinGram.joinGram_actual_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.joinGram_actual_cycles

/--
info: 'TopComb.BorelDiagonal.JoinGram.finite_homology_manifold_all_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.finite_homology_manifold_all_gram

/--
info: 'TopComb.BorelDiagonal.JoinGram.halfPatterns_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.halfPatterns_length

/--
info: 'TopComb.BorelDiagonal.JoinGram.halfPatterns_members' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.halfPatterns_members

/--
info: 'TopComb.BorelDiagonal.JoinGram.standardHalf_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.standardHalf_enum

/--
info: 'TopComb.BorelDiagonal.JoinGram.standardHalf_eval_octahedra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.standardHalf_eval_octahedra

/--
info: 'TopComb.BorelDiagonal.JoinGram.actual_octahedral_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.actual_octahedral_C2

/--
info: 'TopComb.BorelDiagonal.JoinGram.actual_octahedral_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.JoinGram.actual_octahedral_cycle

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.basisChain_grade' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.basisChain_grade

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.basisChain_bd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.basisChain_bd

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.basisChain_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.basisChain_boundary

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.actualB_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.actualB_rank

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.actualB_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.actualB_symm

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.actualB_boundary_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.actualB_boundary_eval

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.actualB_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.actualB_C1

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.actualB_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.actualB_C2

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.actual_cycle_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.actual_cycle_form

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.finite_manifold_robust_conic_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.finite_manifold_robust_conic_rank

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.finite_manifold_robust_face_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.finite_manifold_robust_face_count

/--
info: 'TopComb.BorelDiagonal.RobustAdapter.finite_manifold_complete_skeleton_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelDiagonal.RobustAdapter.finite_manifold_complete_skeleton_bound
