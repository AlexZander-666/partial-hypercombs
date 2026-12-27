import CombSupport

/-! Statement, definition, and transitive axiom audit. -/

#print PartialComb.Row
#print PartialComb.NN
#print PartialComb.Live
#print PartialComb.L
#print PartialComb.mulRow
#print PartialComb.Before
#print PartialComb.minor
#print PartialComb.stepRow
#check PartialComb.remainder
#print axioms PartialComb.remainder
#check PartialComb.splitStep
#print axioms PartialComb.splitStep
#check PartialComb.NN.shift
#print axioms PartialComb.NN.shift
#check PartialComb.NN.add
#print axioms PartialComb.NN.add
#check PartialComb.NN.scale
#print axioms PartialComb.NN.scale
#check PartialComb.Live.shift
#print axioms PartialComb.Live.shift
#check PartialComb.Before.refl
#print axioms PartialComb.Before.refl
#check PartialComb.Before.shift
#print axioms PartialComb.Before.shift
#check PartialComb.Before.minor_nn
#print axioms PartialComb.Before.minor_nn
#check PartialComb.Before.add_right
#print axioms PartialComb.Before.add_right
#check PartialComb.Before.add_left
#print axioms PartialComb.Before.add_left
#check PartialComb.Before.scale_left
#print axioms PartialComb.Before.scale_left
#check PartialComb.Before.scale_right
#print axioms PartialComb.Before.scale_right
#check PartialComb.Before.trans
#print axioms PartialComb.Before.trans
#check PartialComb.before_of_adjacent
#print axioms PartialComb.before_of_adjacent
#check PartialComb.tooth_term
#print axioms PartialComb.tooth_term
#print PartialComb.Good
#check PartialComb.Good.liveU
#print axioms PartialComb.Good.liveU
#check PartialComb.Good.liveW
#print axioms PartialComb.Good.liveW
#check PartialComb.Good.lcU
#print axioms PartialComb.Good.lcU
#check PartialComb.Good.uf
#print axioms PartialComb.Good.uf
#check PartialComb.Good.fl
#print axioms PartialComb.Good.fl
#check PartialComb.Good.nf
#print axioms PartialComb.Good.nf
#check PartialComb.Good.liveF
#print axioms PartialComb.Good.liveF
#check PartialComb.Good.lcF
#print axioms PartialComb.Good.lcF
#check PartialComb.Good.step_adj
#print axioms PartialComb.Good.step_adj
#check PartialComb.Good.step
#print axioms PartialComb.Good.step
#print PartialComb.delta
#print PartialComb.mixed
#print PartialComb.Separate
#check PartialComb.delta_minor
#print axioms PartialComb.delta_minor
#check PartialComb.mixed_minor
#print axioms PartialComb.mixed_minor
#check PartialComb.delta_sum
#print axioms PartialComb.delta_sum
#check PartialComb.Separate.signs
#print axioms PartialComb.Separate.signs
#check PartialComb.Separate.total
#print axioms PartialComb.Separate.total
#check PartialComb.Good.separateStep
#print axioms PartialComb.Good.separateStep
#print PartialComb.unitRow
#check PartialComb.unit_nn
#print axioms PartialComb.unit_nn
#check PartialComb.unit_lc
#print axioms PartialComb.unit_lc
#print PartialComb.Valid
#check PartialComb.initial
#print axioms PartialComb.initial
#print PartialComb.spineRow
#check PartialComb.spine_decomp
#print axioms PartialComb.spine_decomp
#check PartialComb.Valid.next
#print axioms PartialComb.Valid.next
#print PartialComb.Family
#print PartialComb.slice
#print PartialComb.counts
#print PartialComb.miss
#print PartialComb.hit
#print PartialComb.fresh
#print PartialComb.pick
#print PartialComb.extend
#check PartialComb.mem_pick
#print axioms PartialComb.mem_pick
#check PartialComb.mem_miss
#print axioms PartialComb.mem_miss
#check PartialComb.mem_hit
#print axioms PartialComb.mem_hit
#check PartialComb.fresh.forMiss
#print axioms PartialComb.fresh.forMiss
#check PartialComb.fresh.sub
#print axioms PartialComb.fresh.sub
#check PartialComb.decompose
#print axioms PartialComb.decompose
#check PartialComb.fresh.forSlice
#print axioms PartialComb.fresh.forSlice
#check PartialComb.fresh.pick_inj
#print axioms PartialComb.fresh.pick_inj
#check PartialComb.fresh.pick_card
#print axioms PartialComb.fresh.pick_card
#check PartialComb.fresh.insert_size
#print axioms PartialComb.fresh.insert_size
#check PartialComb.fresh.pick_slice
#print axioms PartialComb.fresh.pick_slice
#check PartialComb.fresh.pick_counts
#print axioms PartialComb.fresh.pick_counts
#check PartialComb.fresh.disjoint
#print axioms PartialComb.fresh.disjoint
#check PartialComb.counts_union
#print axioms PartialComb.counts_union
#check PartialComb.new_miss
#print axioms PartialComb.new_miss
#check PartialComb.new_hit
#print axioms PartialComb.new_hit
#check PartialComb.pick_misses_old
#print axioms PartialComb.pick_misses_old
#check PartialComb.old_miss
#print axioms PartialComb.old_miss
#check PartialComb.old_hit
#print axioms PartialComb.old_hit
#check PartialComb.extend_counts
#print axioms PartialComb.extend_counts
#check PartialComb.new_counts
#print axioms PartialComb.new_counts
#check PartialComb.old_counts
#print axioms PartialComb.old_counts
#print PartialComb.Net
#print PartialComb.Net.faces
#print PartialComb.Net.join
#check PartialComb.Net.mem_faces
#print axioms PartialComb.Net.mem_faces
#check PartialComb.Net.join_iff
#print axioms PartialComb.Net.join_iff
#check PartialComb.Net.fresh_faces
#print axioms PartialComb.Net.fresh_faces
#check PartialComb.Net.erase_new
#print axioms PartialComb.Net.erase_new
#check PartialComb.Net.old_stays
#print axioms PartialComb.Net.old_stays
#check PartialComb.Net.insert_new
#print axioms PartialComb.Net.insert_new
#check PartialComb.Net.faces_join
#print axioms PartialComb.Net.faces_join
#print PartialComb.Vertex
#print PartialComb.core
#print PartialComb.leaves
#print PartialComb.spineEdge
#print PartialComb.toothEdge
#print PartialComb.vertices
#print PartialComb.edges
#print PartialComb.count
#print PartialComb.seed
#print PartialComb.adorn
#print PartialComb.appendSpine
#print PartialComb.prefixNet
#check PartialComb.card_core
#print axioms PartialComb.card_core
#check PartialComb.card_leaves
#print axioms PartialComb.card_leaves
#check PartialComb.joint_mem
#print axioms PartialComb.joint_mem
#check PartialComb.vertices_succ
#print axioms PartialComb.vertices_succ
#check PartialComb.edges_succ
#print axioms PartialComb.edges_succ
#check PartialComb.join_pts
#print axioms PartialComb.join_pts
#check PartialComb.adorn_pts
#print axioms PartialComb.adorn_pts
#check PartialComb.adorn_edges
#print axioms PartialComb.adorn_edges
#check PartialComb.last_joint
#print axioms PartialComb.last_joint
#check PartialComb.prefix_pts
#print axioms PartialComb.prefix_pts
#check PartialComb.prefix_edges
#print axioms PartialComb.prefix_edges
#check PartialComb.fresh_core
#print axioms PartialComb.fresh_core
#check PartialComb.fresh_tooth
#print axioms PartialComb.fresh_tooth
#check PartialComb.resume_count
#print axioms PartialComb.resume_count
#print PartialComb.A
#print PartialComb.B
#print PartialComb.tw
#check PartialComb.tw_nn
#print axioms PartialComb.tw_nn
#check PartialComb.seed_faces
#print axioms PartialComb.seed_faces
#check PartialComb.seed_A
#print axioms PartialComb.seed_A
#check PartialComb.seed_B
#print axioms PartialComb.seed_B
#check PartialComb.tooth_rows
#print axioms PartialComb.tooth_rows
#check PartialComb.spine_rows
#print axioms PartialComb.spine_rows
#check PartialComb.base_rows
#print axioms PartialComb.base_rows
#check PartialComb.next_rows
#print axioms PartialComb.next_rows
#check PartialComb.valid_rows
#print axioms PartialComb.valid_rows
#check PartialComb.all_signs
#print axioms PartialComb.all_signs
#check PartialComb.delta_faces
#print axioms PartialComb.delta_faces
#check PartialComb.log_concave
#print axioms PartialComb.log_concave
#check PartialComb.task26
#print axioms PartialComb.task26
#print PartialComb.Band
#print PartialComb.height
#print PartialComb.flag
#check PartialComb.height_zero
#print axioms PartialComb.height_zero
#check PartialComb.height_step
#print axioms PartialComb.height_step
#check PartialComb.band_unit
#print axioms PartialComb.band_unit
#check PartialComb.sum_pos
#print axioms PartialComb.sum_pos
#check PartialComb.Band.grow
#print axioms PartialComb.Band.grow
#check PartialComb.Band.tooth
#print axioms PartialComb.Band.tooth
#check PartialComb.Band.add_inside
#print axioms PartialComb.Band.add_inside
#check PartialComb.Band.spine
#print axioms PartialComb.Band.spine
#print PartialComb.Supports
#check PartialComb.supports
#print axioms PartialComb.supports
#check PartialComb.B_support
#print axioms PartialComb.B_support
#check PartialComb.faces_support
#print axioms PartialComb.faces_support
#check PartialComb.height_eq
#print axioms PartialComb.height_eq
#check PartialComb.count_support
#print axioms PartialComb.count_support
#check PartialComb.interior_iff
#print axioms PartialComb.interior_iff
