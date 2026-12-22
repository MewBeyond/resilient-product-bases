import Conventions

/-! Definitions, public statements and their complete dependency reports. -/

#print Bases.flag
#print Bases.Mixture
#print Bases.Law
#print Bases.Law.instCoeFunForallForallReal
#print Bases.Law.point
#print Bases.Law.mix
#print Bases.Law.bind
#print Bases.Law.map
#print Bases.Law.instZero
#print Bases.Law.instAdd
#print Bases.Law.instAddCommMonoid
#print Bases.Law.Associated
#print Bases.Null
#print Bases.Limited
#print Bases.Chance
#print Bases.weights
#print Bases.bits
#print Bases.draw
#print Bases.Edges
#print Bases.Hits
#print Bases.cover
#print Bases.packing
#print Bases.Rule
#print Bases.score
#print Bases.active
#print Bases.costs
#print Bases.tag
#print Bases.Switch.short
#print Bases.Switch.test
#print Bases.Switch.near
#print Bases.Switch.forced
#print Bases.missing
#print Bases.contains
#print Bases.joint
#print Bases.marg
#print Bases.bit
#print Bases.cov
#print Bases.off
#print Bases.row
#print Bases.total
#print Bases.spanRows
#print Bases.pairs
#print Bases.Test
#print Bases.variation
#print Bases.TV
#print Bases.reps
#print Bases.pool
#print Bases.incident
#print Bases.central
#print Bases.roots
#print Bases.orbit
#print Bases.conjugators
#print Bases.labels
#print Bases.links
#print Bases.solo
#print Bases.mass
#print Bases.psi
#print Bases.capped
#print Bases.pois
#print Bases.Rapid
#print Bases.tally
#print Bases.correlation
#print Bases.review
#print Bases.blend
#print Bases.drift
#print Bases.discrepancy
#print Bases.prior
#print Bases.Sequence
#print Bases.delta
#print Bases.Flow
#print Bases.cutoff
#print Bases.energy
#print Bases.marked
#print Bases.Factor.fold
#print Bases.Factor.term
#print Bases.peers
#print Bases.orderR
#print Bases.scale
#print Bases.logN
#print Bases.cent
#print Bases.cl
#print Bases.rt
#print Bases.rate
#print Bases.common
#print Bases.exclusive
#print Bases.mu
#print Bases.failure
#print Bases.intensity
#print Bases.Switch.chance
#print Bases.Switch.bill
#print Bases.Switch.step
#print Bases.Close
#print Bases.unsquare
#print Bases.twist
#print Bases.PairGroup
#print Bases.PairGroup.coords
#print Bases.PairGroup.finite
#print Bases.PairGroup.instOne
#print Bases.PairGroup.instMul
#print Bases.PairGroup.instInv
#print Bases.PairGroup.group
#print Bases.values
#print Bases.Slope
#print Bases.Crossing
#print Bases.pick
#print Bases.thetaSum
#print Bases.curve
#print Bases.yCenter
#print Bases.bCenter
#print Bases.yadinSum
#print Bases.Theta
#print Bases.threshold
#print Bases.Switch.model
#print Bases.dev
#print Bases.cost
#print Bases.tiltSlope
#print Bases.barrier
#print Bases.logK
#print Bases.logError
#print Bases.CubeOK
#print Bases.circle
#print Bases.missingValues
#print Bases.Stable
#print Bases.Agree
#print Bases.mask
#print Bases.mark
#print Bases.fibre
#print Bases.saddle
#print Bases.saddleRoot
#print Bases.limitGap
#print Bases.envelope
#print Bases.optimum
#print Bases.charge
#print Bases.slackGap
#print Bases.tiltCenter
#print Bases.gap
#print Bases.centProb
#print Bases.coupled
#print Bases.cellMass
#print Bases.overlap
#print Bases.pairLaw
#print Bases.reference
#print Bases.defects
#print Bases.observed
#print Bases.uniformOn
#print Bases.fair
#print Bases.permute
#print Bases.SymmetricLaw
#print Bases.symAvg
#print Bases.fixed
#print Bases.iid
#print Bases.Scheme
#print Bases.sample
#print Bases.sharedTail
#print Bases.costConst
#print Bases.slack
#print Bases.Envelope
#print Bases.Twice
#print Bases.represented
#print Bases.full
#print Bases.resilient
#print Bases.Triangle.edges
#print Bases.Triangle.vertices
#print Bases.restrictAvg
#print Bases.loss
#print Bases.transfer
#print Bases.penalty
#print Bases.separate
#print Bases.heavy
#print Bases.price
#print Bases.survive
#print Bases.clear
#print Bases.safe
#print Bases.classes
#print Bases.expectedDefects
#print Bases.Below
#print Bases.outside
#print Bases.tooHigh
#print Bases.tooLow
#print Bases.bracketCost
#print Bases.expectation
#print Bases.countTV
#print Bases.atomMass
#print Bases.bell
#print Bases.Phi
#print Bases.indexP
#print Bases.intervalP
#print Bases.slab
#print Bases.spread
#print Bases.densityP
#print Bases.Truncated
#print Bases.weight
#print Bases.premium
#print Bases.Matches
#print Bases.lo
#print Bases.hi
#print Bases.risk
#print Bases.Bracket
#print Bases.actual
#print Bases.countAt
#print Bases.numberAt
#print Bases.bivar
#print Bases.Play
#print Bases.Play.n
#print Bases.Play.L
#print Bases.Play.x
#print Bases.Play.lam
#print Bases.Play.Q
#print Bases.Play.D
#print Bases.Play.O
#print Bases.Play.B
#print Bases.Play.d
#print Bases.Play.low
#print Bases.Play.high
#print Bases.Play.u
#print Bases.Play.relative
#print Bases.Play.residue
#print Bases.Play.classValue
#print Bases.Play.top
#print Bases.Play.Fits
#print Bases.Regime
#print Bases.LightAt
#print Bases.BoundedMean
#print Bases.GrowingMean
#print Bases.turn
#print Bases.oneMore
#print Bases.stepD
#print Bases.difference
#print Bases.bend
#print Bases.tilted
#print Bases.thinner
#print Bases.ray
#print Bases.residual
#print Bases.centering
#print Bases.bulk
#print Bases.bulkRoot
#print Bases.taper
#print Bases.Smooth
#print Bases.GaussianFlow.stretchBy
#print Bases.GaussianFlow.height
#print Bases.GaussianFlow.offset
#print Bases.GaussianFlow.density
#print Bases.GaussianFlow.velocity
#print Bases.GaussianFlow.uv
#print Bases.GaussianFlow.drift
#print Bases.absent
#print Bases.avoids
#print Bases.Dimers
#print Bases.bonus
#print Bases.Profile.imbalance
#print Bases.Profile.remainder
#print Bases.Profile.spare
#print Bases.leadGap
#print Bases.secondary
#print Bases.radial
#print Bases.wedge
#print Bases.slope
#print Bases.corrParam
#print Bases.arcTerm
#print Bases.Phi2
#print Bases.Play.run
#print Bases.Play.auto
#print Bases.Setup
#print Bases.NearSize
#print Bases.Proximity
#print Bases.GaussianFlow.drop
#print Bases.GaussianFlow.shift
#print Bases.GaussianFlow.slopeOf
#print Bases.GaussianFlow.gap
#print Bases.GaussianFlow.ceiling
#print Bases.doublePass
#print Bases.gauss
#print Bases.mixNormal
#print Bases.Critical
#print Bases.normalShift
#print Bases.Phase
#print Bases.experiments
#print Bases.criticalX
#print Bases.superX
#print Bases.canonicalH
#print Bases.fixedH
#print Bases.Profile.Domination
#print Bases.neighbors
#print Bases.exposed
#print Bases.missedBy
#print Bases.doubleChange
#print Bases.Room
#print Bases.slopeCap
#print Bases.screen
#print Bases.LightOn
#print Bases.LightRows
#print Bases.freeAt
#print Bases.forbid
#print Bases.matchBill
#print Bases.listPrice
#print Bases.totalPrice
#print Bases.Subcritical
#print Bases.stretch
#print Bases.alpha
#print Bases.dimRay
#print Bases.allDraws
#print Bases.host
#print Bases.coverAt
#print Bases.Profile.Scores
#print Bases.Profile.readout
#print Bases.Profile.low
#print Bases.Profile.tariff
#print Bases.Profile.costAt
#print Bases.Profile.localTest
#print Bases.Profile.variationAt
#print Bases.Draws.mark
#print Bases.Draws.hit
#print Bases.Draws.portion
#print Bases.Draws.unitP
#print Bases.Draws.localP
#print Bases.Draws.voidP
#print Bases.Draws.visits
#print Bases.Draws.SplitGraph
#print Bases.residueSet
#print Bases.Isolated
#print Bases.Profile.forecast
#print Bases.rise
#print Bases.omitted
#print Bases.binaryLaw
#print Bases.fq
#print Bases.field_finite
#print Bases.binaryPlay
#print Bases.binaryEvent
#print Bases.outer
#print Bases.peak
#print Bases.Profile.diagonalRead
#print Bases.Profile.compareAt
#print Bases.Profile.penalty
#print Bases.Profile.measured
#print Bases.Profile.second
#print Bases.Profile.weightAt
#print Bases.ProductProfile
#print Bases.Cycle
#print Bases.baseLog
#print Bases.idealY
#print Bases.offsetB
#print Bases.idealB
#print Bases.idealD
#print Bases.shiftPay
#print Bases.Spot
#print Bases.excessPair
#print Bases.CoreLabels
#print Bases.Optimal
#print Bases.Play.bench
#print Bases.shareCap
#print Bases.Profile.susceptible
#print Bases.Profile.value
#print Bases.Profile.countLow
#print Bases.Profile.squareCount
#print Bases.Action
#print Bases.Motion
#print Bases.Motion.coords
#print Bases.Motion.instFintype
#print Bases.Motion.instOne
#print Bases.Motion.instMul
#print Bases.Motion.instInv
#print Bases.Motion.instGroup
#print Bases.ThreeModFour
#print Bases.quadraticUnits
#print Bases.affineAction
#print Bases.AffineSquare
#print Bases.Polarized
#print Bases.Decoupled
#print Bases.W
#print Bases.model
#print Bases.oddSize
#print Bases.size_nonzero
#print Bases.fineScale
#print Bases.Tall
#print Bases.Cube
#print Bases.cubeLabels
#print Bases.cubeTest
#print Bases.mixed
#print Bases.sameSide
#print Bases.lap
#print Bases.baseQ
#print Bases.cyclicSize
#print Bases.sharpGroup
#print Bases.Plane
#print Bases.BaseSpace
#print Bases.parityUnit
#print Bases.signedAction
#print Bases.Signed
#print Bases.Signed.vec
#print Bases.Signed.z
#print Bases.Signed.atZ
#print Bases.Profile.fee
#print Bases.Profile.Window
#print Bases.Profile.screened
#print Bases.Witness
#print Bases.tri
#print Bases.affine
#print Bases.signed
#print Bases.special
#print Bases.criticalSeries
#print Bases.superSeries
#print Bases.boundary
#print Bases.Transitions
#print Bases.Draws.avoidExp
#print Bases.BitSpace
#print Bases.Heis
#print Bases.Heis.coords
#print Bases.Heis.finite
#print Bases.Heis.instOne
#print Bases.Heis.instMul
#print Bases.Heis.instInv
#print Bases.Heis.group
#print Bases.Heis.paired
#print Bases.Heis.active
#print Bases.Profile.realTable
#print Bases.Profile.idealTable
#print Bases.RingOfLamps
#print Bases.rotation
#print Bases.Lamp
#print Bases.Lamp.bulb
#print Bases.Lamp.lamp
#print Bases.fiber
#print Bases.necklace
#print Bases.lit
#print Bases.Heis.wordTest
#print Bases.Profile.rowEvent
#print Bases.Profile.discrepancy
#print Bases.Profile.offDiag
#print Bases.raisedX
#print Bases.raised
#print Bases.AtHeight
#print Bases.lampRun
#print Bases.flood
#print Bases.Attained
#print Bases.Profile.slope
#print Bases.Profile.constant
#print Bases.Profile.Prepared
#print Bases.Profile.smallMean
#print Bases.Profile.Scarce
#print Bases.Profile.view
#print Bases.Profile.record
#print Bases.Profile.ask
#print Bases.Profile.below
#print Bases.Profile.inside
#print Bases.Profile.possible
#print Bases.Profile.direction
#print Bases.Profile.Gain
#print Bases.Profile.Stage
#print Bases.Profile.cloud
#print Bases.Profile.shiftPlay
#print Bases.Profile.Biased
#print Bases.Profile.Panel
#print Bases.Profile.budget
#print Bases.Profile.few
#print Bases.Profile.crossAt
#print Bases.Profile.crossBill
#print Bases.Profile.restraint
#print Bases.Profile.localRate
#print Bases.Profile.high
#print Bases.Profile.cut
#print Bases.Profile.modest
#print Bases.Profile.instrument
#print Bases.Profile.Watch
#print Bases.Profile.price
#print Bases.Profile.readLaw
#print Bases.Profile.inspection
#print Bases.Profile.uniformCost
#print Bases.Article.vulnerable
#print Bases.Article.packs
#print Bases.Article.cell
#print Bases.Article.family
#print Bases.Article.wordCoverage
#print Bases.Article.yadinScale
#print Bases.Article.pairedDistance

#check Bases.flag_yes
#check Bases.flag_no
#check Bases.flag_nn
#check Bases.flag_le
#check Bases.flag_mono
#check Bases.flag_and
#check Bases.flag_not
#check Bases.Law.ext
#check Bases.Law.mono
#check Bases.Law.const
#check Bases.Law.add
#check Bases.Law.mul
#check Bases.Law.sum
#check Bases.Law.sub
#check Bases.Law.mulR
#check Bases.Law.congr
#check Bases.Law.upper
#check Bases.Law.lower
#check Bases.Law.nn
#check Bases.Law.le
#check Bases.Law.abs
#check Bases.Law.bound
#check Bases.Law.swap
#check Bases.Law.point_apply
#check Bases.Law.map_apply
#check Bases.Law.bind_apply
#check Bases.Law.add_const
#check Bases.Law.sub_const
#check Bases.Law.swap'
#check Bases.Law.zero_avg
#check Bases.Law.conv
#check Bases.Law.push_add
#check Bases.Law.push_sum
#check Bases.Law.point_assoc
#check Bases.Law.chain
#check Bases.Law.Associated.anti
#check Bases.Law.Associated.map
#check Bases.Law.Associated.pair
#check Bases.Law.assoc_sum
#check Bases.to_sqrt
#check Bases.eventually_pos
#check Bases.squeeze_abs
#check Bases.tendsto_shift
#check Bases.log_sqrt
#check Bases.scaled_small
#check Bases.scale_ratio
#check Bases.ratio_grows
#check Bases.swap_scale
#check Bases.limited_of_nonneg
#check Bases.limited_const
#check Bases.limited_lim
#check Bases.Limited.weaken
#check Bases.Limited.plus
#check Bases.Limited.times
#check Bases.Limited.down
#check Bases.nadd
#check Bases.nsub
#check Bases.nconst
#check Bases.Limited.mul_null
#check Bases.Limited.null_mul
#check Bases.nbound
#check Bases.nsquare
#check Bases.via_diff
#check Bases.via_abs
#check Bases.log_power_div
#check Bases.log_root_null
#check Bases.div_trial
#check Bases.root_dominates
#check Bases.divided_limit
#check Bases.weights_one
#check Bases.weights_nn
#check Bases.bits_eq
#check Bases.bits_empty
#check Bases.bits_step
#check Bases.bits_force
#check Bases.harris
#check Bases.force
#check Bases.draw_hit
#check Bases.draw_tilt
#check Bases.flag_union
#check Bases.flag_sum
#check Bases.hits_exist
#check Bases.cover_spec
#check Bases.cover_le
#check Bases.cover_mono
#check Bases.cover_insert
#check Bases.packing_spec
#check Bases.packing_le
#check Bases.packing_mono
#check Bases.packing_insert
#check Bases.score_mono
#check Bases.score_insert
#check Bases.score_empty
#check Bases.score_pos
#check Bases.costs_mono
#check Bases.costs_off
#check Bases.costs_on
#check Bases.Switch.short_le
#check Bases.Switch.test_mono
#check Bases.Switch.test_anti
#check Bases.Switch.no_touch
#check Bases.Switch.forced_free
#check Bases.short_missing
#check Bases.joint_map
#check Bases.marg_bit
#check Bases.joint_pair
#check Bases.joint_chance
#check Bases.marg_chance
#check Bases.joint_mono
#check Bases.bit_mono
#check Bases.bit_chance
#check Bases.cov_nn
#check Bases.missing_anti
#check Bases.mem_off
#check Bases.row_nn
#check Bases.total_nn
#check Bases.span_nn
#check Bases.pairs_nn
#check Bases.sum_bits
#check Bases.total_card
#check Bases.pairs_le
#check Bases.Chance.dist
#check Bases.Chance.affine
#check Bases.Test.eval
#check Bases.Test.flag
#check Bases.Test.comp
#check Bases.variation_le
#check Bases.le_variation
#check Bases.TV_le
#check Bases.Test.bound
#check Bases.TV_nn
#check Bases.TV_one
#check Bases.TV_symm
#check Bases.TV_triangle
#check Bases.TV_map
#check Bases.reps_iff
#check Bases.pair_match
#check Bases.reps_pair
#check Bases.reps_sub
#check Bases.pool_shape
#check Bases.incident_mem
#check Bases.pool_degree
#check Bases.mem_central
#check Bases.mem_roots
#check Bases.mem_orbit
#check Bases.mem_conjugators
#check Bases.self_orbit
#check Bases.self_central
#check Bases.central_pos
#check Bases.orbit_pos
#check Bases.roots_le
#check Bases.sum_roots
#check Bases.orbit_symm
#check Bases.orbit_trans
#check Bases.orbit_eq
#check Bases.conjugators_card
#check Bases.orbit_mul
#check Bases.central_const
#check Bases.roots_const
#check Bases.mem_labels
#check Bases.labels_pair
#check Bases.links_pair
#check Bases.links_labels
#check Bases.links_size
#check Bases.links_card_eq
#check Bases.product_conjugate
#check Bases.common_orbit
#check Bases.mass_sum
#check Bases.mass_nn
#check Bases.mass_pos
#check Bases.mass_zero
#check Bases.mass_one
#check Bases.mass_base
#check Bases.mass_step
#check Bases.mass_add
#check Bases.psi_zero
#check Bases.psi_one
#check Bases.psi_step
#check Bases.psi_nn
#check Bases.psi_le
#check Bases.psi_chance
#check Bases.psi_ge
#check Bases.psi_pos
#check Bases.psi_mono
#check Bases.capped_nn
#check Bases.cap_sum
#check Bases.capped_sum
#check Bases.pois_eq
#check Bases.pois_stop
#check Bases.pois_atom
#check Bases.flag_range
#check Bases.pois_low
#check Bases.test_cap
#check Bases.same_cap
#check Bases.pois_short
#check Bases.pois_cap
#check Bases.conv_mass
#check Bases.splitting
#check Bases.pois_0
#check Bases.capped_hasSum
#check Bases.psi_log_lower
#check Bases.psi_add
#check Bases.psi_anti
#check Bases.linear_mass
#check Bases.two_masses
#check Bases.trial_error
#check Bases.Rapid.null
#check Bases.Rapid.small
#check Bases.Rapid.congr
#check Bases.Rapid.add
#check Bases.Rapid.sub
#check Bases.Rapid.left
#check Bases.Rapid.right
#check Bases.Rapid.scale
#check Bases.Rapid.power
#check Bases.Rapid.times
#check Bases.Rapid.abs
#check Bases.Rapid.below
#check Bases.Rapid.down
#check Bases.Rapid.from_square
#check Bases.Rapid.resize
#check Bases.rapid_exp
#check Bases.rapid_log
#check Bases.delta_method
#check Bases.log_delta
#check Bases.Rapid.exp_sub
#check Bases.Rapid.near
#check Bases.Rapid.log
#check Bases.Rapid.sqrt_one
#check Bases.Rapid.inv_one
#check Bases.Rapid.product
#check Bases.Rapid.factor
#check Bases.Rapid.log_scale
#check Bases.Rapid.mul_log
#check Bases.Rapid.flip
#check Bases.Rapid.upper_approx
#check Bases.inv_grow
#check Bases.near_ratio
#check Bases.tally_sum
#check Bases.tally_cov
#check Bases.corr_sign
#check Bases.tally_perturb
#check Bases.incident_error
#check Bases.blend_test
#check Bases.insert_test
#check Bases.peel
#check Bases.peel_compare
#check Bases.drift_nn
#check Bases.drift_sub
#check Bases.discrepancy_nn
#check Bases.compare_light
#check Bases.TV_split
#check Bases.TV_direct
#check Bases.prior_zero
#check Bases.prior_step
#check Bases.mass_diff
#check Bases.psi_diff
#check Bases.psi_continuous
#check Bases.prior_tail
#check Bases.cutoff_flow
#check Bases.Flow.delta
#check Bases.prior_sum
#check Bases.energy_diff
#check Bases.lower_shift
#check Bases.lower_one
#check Bases.lower_two
#check Bases.lower_square
#check Bases.last_shift
#check Bases.psi_variance
#check Bases.psi_square_bound
#check Bases.threshold_square
#check Bases.tail_count_bound
#check Bases.conditional_cancel
#check Bases.mass_tilt
#check Bases.tail_tilt
#check Bases.Factor.exp_mass
#check Bases.Factor.sum_majorant
#check Bases.Factor.product_series
#check Bases.Factor.no_roots
#check Bases.Factor.no_finite_factor
#check Bases.solo_iff
#check Bases.solo_pair
#check Bases.center_pair
#check Bases.center_fiber
#check Bases.private_row
#check Bases.private_sum
#check Bases.mem_peers
#check Bases.peers_card
#check Bases.reps_decompose
#check Bases.sum_reps
#check Bases.shared_sum
#check Bases.multiple_labels
#check Bases.order_pos
#check Bases.order_one
#check Bases.cl_one
#check Bases.cl_pos
#check Bases.cent_pos
#check Bases.rt_nn
#check Bases.rt_cent
#check Bases.sum_rt
#check Bases.cl_cent
#check Bases.rate_order
#check Bases.mu_sum
#check Bases.mu_decomp
#check Bases.mu_orbit
#check Bases.rate_range
#check Bases.common_nn
#check Bases.scale_nn
#check Bases.exclusive_lo
#check Bases.mu_rt
#check Bases.mu_nn
#check Bases.mu_hi
#check Bases.mu_lo
#check Bases.mu_half
#check Bases.common_row
#check Bases.common_ratio
#check Bases.valid_failure
#check Bases.intensity_nn
#check Bases.Switch.to_force
#check Bases.Switch.shift_nn
#check Bases.Switch.shift_error
#check Bases.Switch.switch_exact
#check Bases.Switch.chance_nn
#check Bases.Switch.chance_mono
#check Bases.Switch.edge_lower
#check Bases.Switch.pois_lower
#check Bases.Switch.edge_error
#check Bases.Switch.tag_zero
#check Bases.Switch.local_bound
#check Bases.Close.zero
#check Bases.Close.symm
#check Bases.Close.trans
#check Bases.Close.mono
#check Bases.Close.avg
#check Bases.Close.half
#check Bases.Close.error
#check Bases.square_injective
#check Bases.unsquare_spec
#check Bases.unsquare_sq
#check Bases.unsquare_zero
#check Bases.unsquare_power
#check Bases.unsquare_add
#check Bases.twist_assoc
#check Bases.twist_sq
#check Bases.twist_symm
#check Bases.PairGroup.mul_law
#check Bases.PairGroup.unit_law
#check Bases.PairGroup.inv_law
#check Bases.PairGroup.order
#check Bases.PairGroup.sum_all
#check Bases.PairGroup.square
#check Bases.PairGroup.cent_iff
#check Bases.PairGroup.second_free
#check Bases.PairGroup.centrals
#check Bases.PairGroup.root_count
#check Bases.PairGroup.ratios
#check Bases.PairGroup.same_multiset
#check Bases.Slope.left
#check Bases.Slope.right
#check Bases.Slope.locate
#check Bases.Slope.unique
#check Bases.Slope.error
#check Bases.make_crossing
#check Bases.pick_nn
#check Bases.pick_mono
#check Bases.pick_ok
#check Bases.pick_sq
#check Bases.pick_exact
#check Bases.reselect
#check Bases.curve_formula
#check Bases.theta_slope
#check Bases.curve_slope
#check Bases.curve_le
#check Bases.theta_bounds
#check Bases.logN_range
#check Bases.theta_cross
#check Bases.curve_cross
#check Bases.yc
#check Bases.bc
#check Bases.center_order
#check Bases.y_range
#check Bases.yadin_equation
#check Bases.yadin_identity
#check Bases.threshold_nn
#check Bases.Switch.bill_nn
#check Bases.Switch.replace_one
#check Bases.Switch.replacement
#check Bases.Switch.touch_bound
#check Bases.Switch.near_flip
#check Bases.Switch.charge
#check Bases.stirling_mass
#check Bases.dev_log_bound
#check Bases.dev_remainder
#check Bases.tail_sandwich
#check Bases.mass_psi
#check Bases.point_ratio
#check Bases.tail_power
#check Bases.cost_pos
#check Bases.tiltSlope_pos
#check Bases.barrier_pos
#check Bases.cost_split
#check Bases.cost_scale
#check Bases.cost_lower
#check Bases.psi_mass_limit
#check Bases.logError_formula
#check Bases.precise_tail
#check Bases.odd_binary
#check Bases.no_three
#check Bases.cube_injective
#check Bases.cube_counts
#check Bases.norm_unit
#check Bases.norm_diagonal
#check Bases.norm_vertical
#check Bases.circle_nonzero
#check Bases.circle_count
#check Bases.collision
#check Bases.zero_fibre
#check Bases.cubic_triple
#check Bases.value_sizes
#check Bases.fibre_first
#check Bases.fibre_second
#check Bases.cubic_defect
#check Bases.cap_add
#check Bases.Stable.shift
#check Bases.Stable.short
#check Bases.Agree.symm
#check Bases.Agree.trans
#check Bases.Agree.weaken
#check Bases.Agree.add
#check Bases.Agree.sum
#check Bases.mark_zero
#check Bases.mark_add
#check Bases.mark_sum
#check Bases.Law.fixed
#check Bases.agree_cell
#check Bases.agree_group
#check Bases.agree_omit
#check Bases.bulk_reserve
#check Bases.reserve_one
#check Bases.reserve_two
#check Bases.b_range
#check Bases.tangent_label
#check Bases.pick_term
#check Bases.tangent_sum
#check Bases.saddle_mono
#check Bases.saddle_cross
#check Bases.saddle_grow
#check Bases.limit_exp
#check Bases.square_complete
#check Bases.saddle_charge
#check Bases.sqrt_charge
#check Bases.gap_bound_core
#check Bases.stability_envelope
#check Bases.gap_upper
#check Bases.coupled_blocks
#check Bases.cellMass_single
#check Bases.cellMass_pair
#check Bases.cellMass_other
#check Bases.pool_mono
#check Bases.coupled_local
#check Bases.coupled_single
#check Bases.overlap_symm
#check Bases.overlap_zero
#check Bases.overlap_nn
#check Bases.overlap_le
#check Bases.agree_private
#check Bases.model_partition
#check Bases.coupled_pair
#check Bases.defects_anti
#check Bases.observed_assoc
#check Bases.step_assoc
#check Bases.coupled_assoc
#check Bases.reference_assoc
#check Bases.observed_joint
#check Bases.reference_joint
#check Bases.reference_marg
#check Bases.uniformOn_avg
#check Bases.uniformOn_congr
#check Bases.fair_avg
#check Bases.fair_perm
#check Bases.permute_id
#check Bases.permute_mul
#check Bases.permute_card
#check Bases.permute_le
#check Bases.permute_into
#check Bases.symAvg_perm
#check Bases.symAvg_eq
#check Bases.iid_zero
#check Bases.iid_succ
#check Bases.sym_sum
#check Bases.fixed_avg
#check Bases.fixed_sym
#check Bases.coin_sym
#check Bases.iid_sym
#check Bases.cons_support
#check Bases.iid_words
#check Bases.sharedTail_zero
#check Bases.pairLaw_eval
#check Bases.reference_pair
#check Bases.independent_pair
#check Bases.coupled_peers
#check Bases.energy_convex
#check Bases.shared_convex
#check Bases.convex_origin
#check Bases.covariance_chord
#check Bases.shared_marginal
#check Bases.marked_psi
#check Bases.shared_variance
#check Bases.shared_decay
#check Bases.reference_total
#check Bases.row_peer_sum
#check Bases.row_central
#check Bases.row_chord
#check Bases.row_bound
#check Bases.row_decay
#check Bases.pool_cost
#check Bases.costConst_nn
#check Bases.budget
#check Bases.compare_tuple
#check Bases.compare_loops
#check Bases.high_reference
#check Bases.high_observed
#check Bases.slack_nn
#check Bases.tuple_envelope
#check Bases.Law.cs
#check Bases.Twice.origin
#check Bases.Twice.add
#check Bases.Twice.pair
#check Bases.reference_twice
#check Bases.factorial_bound
#check Bases.active_iff
#check Bases.removed_iff
#check Bases.deletion_min
#check Bases.packing_max
#check Bases.deletion_exact
#check Bases.one_exact
#check Bases.Triangle.contains
#check Bases.Triangle.exact_cost
#check Bases.Triangle.cycle
#check Bases.Triangle.transpositions
#check Bases.restrict_step
#check Bases.heavy_step
#check Bases.heavy_compare
#check Bases.marg_error
#check Bases.total_error
#check Bases.drift_env
#check Bases.pair_error
#check Bases.row_error
#check Bases.loss_nn
#check Bases.transfer_nn
#check Bases.loss_bound
#check Bases.transfer_bound
#check Bases.discrepancy_bound
#check Bases.labelled_bound
#check Bases.bits_joint
#check Bases.bits_marg
#check Bases.bits_row
#check Bases.separate_bound
#check Bases.heavy_bound
#check Bases.span_bound
#check Bases.span_light
#check Bases.span_reference
#check Bases.price_nn
#check Bases.price_ge
#check Bases.loss_price
#check Bases.total_price
#check Bases.transfer_price
#check Bases.penalty_price
#check Bases.survive_chance
#check Bases.survive_change
#check Bases.cov_diag
#check Bases.full_cov
#check Bases.variance_identity
#check Bases.variance_bound
#check Bases.survive_var
#check Bases.sample_var
#check Bases.large_void
#check Bases.reference_void
#check Bases.clear_empty
#check Bases.clear_univ
#check Bases.clear_ok
#check Bases.clear_change
#check Bases.clear_add
#check Bases.clear_union
#check Bases.safe_stable
#check Bases.clear_map
#check Bases.safe_union
#check Bases.reference_clear
#check Bases.pool_disjoint
#check Bases.support_congr
#check Bases.safe_translate
#check Bases.block_independence
#check Bases.classes_cover
#check Bases.classes_unique
#check Bases.class_product
#check Bases.conjugacy_product
#check Bases.symAvg_test
#check Bases.order_symAvg
#check Bases.expected_avg
#check Bases.expected_anti
#check Bases.test_change
#check Bases.order_test
#check Bases.order_sandwich
#check Bases.ordered_survive
#check Bases.draw_below
#check Bases.Below.mono
#check Bases.Below.diff
#check Bases.Below.flip
#check Bases.bracket_point
#check Bases.bracket_bound
#check Bases.size_compare
#check Bases.large_sample
#check Bases.bits_congr
#check Bases.bits_count_step
#check Bases.count_approx
#check Bases.exp_sum
#check Bases.expectation_chance
#check Bases.countTV_nn
#check Bases.poisson_comparison
#check Bases.expectation_void
#check Bases.void_poisson
#check Bases.discrete_sum
#check Bases.variation_event
#check Bases.atom_total
#check Bases.TV_formula
#check Bases.countTV_formula
#check Bases.stable_cut
#check Bases.cut_translate
#check Bases.law_cut
#check Bases.block_law
#check Bases.split_orbit
#check Bases.double_sum
#check Bases.uncapped_fin
#check Bases.uncapped
#check Bases.reference_hasSum
#check Bases.bell_pos
#check Bases.bell_neg
#check Bases.bell_cont
#check Bases.bell_int
#check Bases.bell_one
#check Bases.Phi_range
#check Bases.bell_dom
#check Bases.bell_test
#check Bases.intervalP_iff
#check Bases.spread_tsum
#check Bases.slab_int
#check Bases.slab_avg
#check Bases.slab_nn
#check Bases.spread_integral
#check Bases.unit_test
#check Bases.spread_int
#check Bases.densityP_int
#check Bases.densityP_unit
#check Bases.spread_bounds
#check Bases.spread_eq
#check Bases.bell_squeeze
#check Bases.spread_trap
#check Bases.spread_limit
#check Bases.weighted_rec
#check Bases.weight_base
#check Bases.weight_nn
#check Bases.restrict_range
#check Bases.Truncated.stop
#check Bases.budget_incr
#check Bases.Truncated.empty
#check Bases.Truncated.recursion
#check Bases.geometric_cost
#check Bases.exp_budget
#check Bases.tuple_truncated
#check Bases.Truncated.compare
#check Bases.review_outside
#check Bases.Truncated.full
#check Bases.coin_error
#check Bases.iid_le
#check Bases.repeat_cost
#check Bases.iid_step
#check Bases.draws_total
#check Bases.repeat_tail
#check Bases.draw_total
#check Bases.draw_deviate
#check Bases.sample_sym
#check Bases.sample_bound
#check Bases.Bracket.valid
#check Bases.Bracket.shift
#check Bases.Bracket.pair
#check Bases.Bracket.bill
#check Bases.Bracket.bottom
#check Bases.Bracket.top
#check Bases.Bracket.middle
#check Bases.coin_actual
#check Bases.transfer_size
#check Bases.transfer_survive
#check Bases.mu_mono
#check Bases.intensity_anti
#check Bases.mono_bracket
#check Bases.mu_increment
#check Bases.shift_growth
#check Bases.mean_bracket
#check Bases.count_chance
#check Bases.count_vanish
#check Bases.count_all
#check Bases.count_zero
#check Bases.sum_indicators
#check Bases.card_partition
#check Bases.class_factor
#check Bases.dev_limit
#check Bases.local_normal
#check Bases.index_scale
#check Bases.density_normal
#check Bases.normal_tests
#check Bases.psi_average
#check Bases.normal_lower
#check Bases.Phi_flip
#check Bases.Phi_zero
#check Bases.Phi_deriv
#check Bases.Phi_cont
#check Bases.Phi_strict
#check Bases.Phi_pos
#check Bases.Phi_lt_one
#check Bases.bivar_ok
#check Bases.Play.n_pos
#check Bases.Play.n_one
#check Bases.Play.L_nn
#check Bases.Play.L_exp
#check Bases.Play.u_nn
#check Bases.Play.x_nn
#check Bases.Play.surv_Q
#check Bases.Regime.weaken
#check Bases.Regime.log_grow
#check Bases.Regime.scale_grow
#check Bases.Regime.prob
#check Bases.Regime.allowance
#check Bases.Regime.selection
#check Bases.Regime.small_log
#check Bases.Regime.prob_null
#check Bases.Regime.budget_limit
#check Bases.Regime.d_null
#check Bases.Regime.has_bracket
#check Bases.Regime.risk_limit
#check Bases.Regime.radius_budget
#check Bases.Regime.multiplier
#check Bases.Regime.residue_limit
#check Bases.Regime.residue_one
#check Bases.Regime.residue_zero
#check Bases.turn_congr
#check Bases.turn_card
#check Bases.turn_nn
#check Bases.turn_anti
#check Bases.oneMore_sym
#check Bases.fixed_bound
#check Bases.turn_diff
#check Bases.oneMore_formula
#check Bases.turn_difference
#check Bases.turn_mixed
#check Bases.bend_incr
#check Bases.bend_mono
#check Bases.change_deriv
#check Bases.grid_rem
#check Bases.size_rem
#check Bases.force_one
#check Bases.draw_gradient
#check Bases.draw_center
#check Bases.bend_gradient
#check Bases.draw_taylor
#check Bases.tilted_test
#check Bases.tilt_step
#check Bases.thinner_step
#check Bases.thinner_base
#check Bases.Truncated.first
#check Bases.Truncated.second
#check Bases.Truncated.detect
#check Bases.ray_pos
#check Bases.ray_ok
#check Bases.ray_cost
#check Bases.normalized_ratio
#check Bases.normalized_dev
#check Bases.center_shift
#check Bases.offset_shift
#check Bases.bulk_split
#check Bases.bulk_critical
#check Bases.bulk_super
#check Bases.psi_strict
#check Bases.bulk_root_exists
#check Bases.bulk_strict
#check Bases.bulk_unique
#check Bases.bulk_precision
#check Bases.bulk_window
#check Bases.taper_mono
#check Bases.taper_one
#check Bases.draw_square
#check Bases.draw_taper
#check Bases.weighted_draw
#check Bases.turn_last
#check Bases.turn_down
#check Bases.unit_curvature
#check Bases.turn_absolute
#check Bases.Smooth.large_index
#check Bases.Smooth.small_index
#check Bases.Smooth.curvature
#check Bases.Smooth.fixed_error
#check Bases.Smooth.fixed_step
#check Bases.GaussianFlow.stretchBy_pos
#check Bases.GaussianFlow.stretchBy_sq
#check Bases.GaussianFlow.offset_bound
#check Bases.GaussianFlow.stretchBy_diff
#check Bases.GaussianFlow.density_diff
#check Bases.GaussianFlow.height_cont
#check Bases.GaussianFlow.density_integrable
#check Bases.GaussianFlow.velocity_bound
#check Bases.GaussianFlow.velocity_diff
#check Bases.GaussianFlow.bell_der
#check Bases.GaussianFlow.height_der
#check Bases.GaussianFlow.drift_der
#check Bases.GaussianFlow.gauss_l1
#check Bases.GaussianFlow.withBell
#check Bases.GaussianFlow.withPhi
#check Bases.GaussianFlow.drift_int
#check Bases.GaussianFlow.velocity_eval
#check Bases.zeroHit
#check Bases.adjacent_gain
#check Bases.absent_anti
#check Bases.avoids_union
#check Bases.avoids_one
#check Bases.avoids_pair
#check Bases.disjoint_size
#check Bases.avoids_base
#check Bases.avoids_adjacent
#check Bases.avoids_excess
#check Bases.avoids_lower
#check Bases.dimers_reps
#check Bases.loopfree_mean
#check Bases.loopfree_size
#check Bases.missing_one_label
#check Bases.marginal_bonus
#check Bases.coin_lower
#check Bases.Profile.variation_increment
#check Bases.Profile.empty_remainder
#check Bases.Profile.thinning_empty
#check Bases.Profile.sum_count
#check Bases.Profile.spare_small
#check Bases.Profile.spare_sq
#check Bases.Profile.extra_moment
#check Bases.Profile.remainder_bound
#check Bases.saddle_log
#check Bases.saddle_origin
#check Bases.saddle_ratio
#check Bases.saddle_div
#check Bases.saddle_phi
#check Bases.saddle_expansion
#check Bases.saddle_leading
#check Bases.secondary_negative
#check Bases.lead_ratio
#check Bases.rapid_center
#check Bases.rapid_slack
#check Bases.envelope_rapid
#check Bases.secondary_upper
#check Bases.centering_gap
#check Bases.gap_small
#check Bases.saddle_rigid
#check Bases.prior_mark
#check Bases.prior_increment
#check Bases.prior_nn
#check Bases.tangent_prior
#check Bases.prior_right
#check Bases.heavy_prior
#check Bases.heavy_quadratic
#check Bases.origin_energy
#check Bases.shared_lower
#check Bases.bell_pair
#check Bases.bell_linear
#check Bases.wedge_diff
#check Bases.wedge_int
#check Bases.slope_dom
#check Bases.wedge_deriv
#check Bases.radial_diff
#check Bases.radial_int
#check Bases.radial_bell
#check Bases.radial_value
#check Bases.slope_integral
#check Bases.param_deriv
#check Bases.arc_diff
#check Bases.wedge_zero
#check Bases.arcsine_law
#check Bases.critical_quadrant
#check Bases.Play.order_run
#check Bases.Play.prob_run
#check Bases.Play.rounding
#check Bases.floor_dist
#check Bases.ceil_dist
#check Bases.setup_ratio
#check Bases.Setup.logs
#check Bases.Setup.scale_null
#check Bases.Setup.error
#check Bases.Play.fits_run
#check Bases.Setup.regime
#check Bases.Setup.auto
#check Bases.Regime.near_p
#check Bases.Regime.near_lo
#check Bases.Regime.near_hi
#check Bases.Proximity.small
#check Bases.Proximity.valid
#check Bases.Proximity.null
#check Bases.Proximity.relative_limit
#check Bases.Proximity.envelope
#check Bases.Proximity.budget_gap
#check Bases.Proximity.price_limit
#check Bases.Proximity.intensity_shift
#check Bases.Proximity.stable_Q
#check Bases.Proximity.limited_Q
#check Bases.Proximity.stable_O
#check Bases.Proximity.growing_Q
#check Bases.Proximity.observed_vanish
#check Bases.Proximity.vanishing_reference
#check Bases.Proximity.penalty_limit
#check Bases.GaussianFlow.translated
#check Bases.GaussianFlow.plackett
#check Bases.GaussianFlow.drop_le
#check Bases.GaussianFlow.drop_mono
#check Bases.GaussianFlow.base_value
#check Bases.GaussianFlow.coefficient
#check Bases.GaussianFlow.flow_compare
#check Bases.GaussianFlow.gaussian_ceiling
#check Bases.GaussianFlow.flow_order
#check Bases.GaussianFlow.centered
#check Bases.GaussianFlow.ceiling_nn
#check Bases.safe_flag
#check Bases.safe_adjoin
#check Bases.clear_one
#check Bases.double_test
#check Bases.pass_formula
#check Bases.clear_two
#check Bases.normal_upper
#check Bases.normal_offset
#check Bases.normal_common
#check Bases.bell_diff
#check Bases.bell_first
#check Bases.bell_second
#check Bases.bell_centered
#check Bases.bell_variance
#check Bases.gauss_const
#check Bases.gauss_mul
#check Bases.gauss_poly
#check Bases.normal_pair_first
#check Bases.normal_pair_second
#check Bases.normal_standard
#check Bases.normal_covariance
#check Bases.mix_cdf
#check Bases.normal_pair_cdf
#check Bases.cutoff_floor
#check Bases.below_floor
#check Bases.light_given
#check Bases.light_uniform
#check Bases.critical_ratio
#check Bases.critical_cost
#check Bases.critical_trial
#check Bases.to_setup
#check Bases.phase_critical
#check Bases.phase_super
#check Bases.Phase.mass
#check Bases.Phase.square_scale
#check Bases.integer_critical
#check Bases.integer_super
#check Bases.fair_indicator
#check Bases.repeat_exp
#check Bases.cost_repeats
#check Bases.Smooth.lose
#check Bases.Smooth.repeats_price
#check Bases.Smooth.uniform_iid
#check Bases.Smooth.sample_error
#check Bases.floor_compare
#check Bases.sparse_iid
#check Bases.Profile.Domination.drift
#check Bases.Profile.Domination.far
#check Bases.Profile.Domination.interior
#check Bases.Profile.Domination.fixed_error
#check Bases.mem_neighbors
#check Bases.neighbor_count
#check Bases.exposed_insert
#check Bases.exposed_count
#check Bases.unexposed
#check Bases.missed_inactive
#check Bases.missed_anti
#check Bases.missed_nn
#check Bases.first_cost
#check Bases.mixed_zero
#check Bases.mixed_charge
#check Bases.mixed_as_avg
#check Bases.one_flip
#check Bases.two_flips
#check Bases.Room.chance
#check Bases.Room.size_pos
#check Bases.Room.cap_lower
#check Bases.Room.connection_bound
#check Bases.Room.contacts
#check Bases.smooth_miss
#check Bases.Regime.growth_survival
#check Bases.Regime.growth_reference
#check Bases.Regime.decondition
#check Bases.Regime.bounded_total
#check Bases.Regime.reference_bound
#check Bases.Regime.diffuse
#check Bases.small_nn
#check Bases.Regime.nonneg
#check Bases.Regime.split
#check Bases.Regime.bounded_coin
#check Bases.Regime.labelled
#check Bases.Regime.survival
#check Bases.screen_assoc
#check Bases.screen_marg
#check Bases.screen_cov
#check Bases.screen_clear
#check Bases.screen_total
#check Bases.screen_span
#check Bases.window_void
#check Bases.LightAt.all
#check Bases.Regime.screened
#check Bases.Regime.noncentral
#check Bases.Regime.selected_small
#check Bases.Regime.incident_sum
#check Bases.Regime.square_sum
#check Bases.Regime.window_limit
#check Bases.Regime.separate_TV
#check Bases.Regime.bernoulli_TV
#check Bases.Regime.poisson_TV
#check Bases.Regime.poisson_void
#check Bases.Regime.max_light
#check Bases.universal_defect_law
#check Bases.Regime.void_light
#check Bases.Regime.unit_light
#check Bases.unit_law
#check Bases.void_at
#check Bases.void_identity
#check Bases.free_anti
#check Bases.free_nonneg
#check Bases.forbid_iff
#check Bases.forbid_symm
#check Bases.void_insert
#check Bases.comm_rate
#check Bases.matched_free
#check Bases.oneMore_match
#check Bases.matching_step
#check Bases.bill_step
#check Bases.match_factor
#check Bases.match_upper
#check Bases.bill_saving
#check Bases.gain_small
#check Bases.fixed_marginal_gap
#check Bases.missed_test
#check Bases.many_roots
#check Bases.price_geo
#check Bases.list_budget
#check Bases.list_shift
#check Bases.list_shift_size
#check Bases.sample_tuple
#check Bases.joint_screen
#check Bases.joint_window
#check Bases.reference_lower
#check Bases.aggregate_lower
#check Bases.bulk_log
#check Bases.Regime.test_mass
#check Bases.Regime.forced
#check Bases.stretch_gt
#check Bases.class_mu
#check Bases.Regime.from_limsup
#check Bases.Regime.phase_tail
#check Bases.stretch_one
#check Bases.stretch_two
#check Bases.alpha_one
#check Bases.alpha_two
#check Bases.phase_light
#check Bases.universal_phase
#check Bases.alpha_two_decimal
#check Bases.alpha_one_decimal
#check Bases.sample_truncation
#check Bases.all_error
#check Bases.Regime.inverse_short
#check Bases.Regime.coin_rate
#check Bases.Regime.xp_null
#check Bases.Regime.price_null
#check Bases.Regime.labelled_rate
#check Bases.dimRay_pos
#check Bases.dimRay_ok
#check Bases.dimRay_cost
#check Bases.sample_detector
#check Bases.Regime.on_curve
#check Bases.Regime.below_unit
#check Bases.Regime.above_unit
#check Bases.width_setup
#check Bases.width_size
#check Bases.below_fraction
#check Bases.above_fraction
#check Bases.allDraws_eq
#check Bases.one_set_question
#check Bases.cover_window
#check Bases.Profile.packing_cover
#check Bases.Profile.lower_rule
#check Bases.Profile.full_read
#check Bases.Profile.read_same
#check Bases.Profile.idle
#check Bases.Profile.alone
#check Bases.Profile.cost_nn
#check Bases.Profile.tariff_nn
#check Bases.Profile.charge_pair
#check Bases.Profile.change_point
#check Bases.Draws.mark_comm
#check Bases.Draws.iid_more
#check Bases.Draws.hit_zero
#check Bases.Draws.hit_add
#check Bases.Draws.positive
#check Bases.Draws.mark_nn
#check Bases.Draws.more_nn
#check Bases.Draws.hit_nn
#check Bases.Draws.hit_upper
#check Bases.Draws.hit_lower
#check Bases.Draws.hit_third
#check Bases.Draws.mean_mark
#check Bases.Draws.times
#check Bases.Draws.portion_nn
#check Bases.Draws.portion_formula
#check Bases.Draws.mark_le
#check Bases.Draws.mark_one
#check Bases.Draws.once
#check Bases.Draws.twice
#check Bases.Draws.mark_two
#check Bases.Draws.mark_three
#check Bases.Draws.tiny_pos
#check Bases.Draws.local_nn
#check Bases.Draws.void_nn
#check Bases.Draws.visit_nn
#check Bases.Draws.void_down
#check Bases.Draws.SplitGraph.append
#check Bases.Draws.SplitGraph.recursion
#check Bases.at_flank
#check Bases.divide_flank
#check Bases.normal_pass
#check Bases.small_noise
#check Bases.normal_fail
#check Bases.scaled_roots
#check Bases.pair_limit
#check Bases.critical_upper
#check Bases.small_class_error
#check Bases.Isolated.card_cl
#check Bases.Isolated.missing
#check Bases.Isolated.failure_bound
#check Bases.Isolated.cost_id
#check Bases.subset_lower
#check Bases.Isolated.bulk_lower
#check Bases.Isolated.bulk_upper
#check Bases.Isolated.mean_upper
#check Bases.clear_orbit
#check Bases.Isolated.orbit_error
#check Bases.Draws.visit_cap
#check Bases.Draws.SplitGraph.mean_cap
#check Bases.Draws.SplitGraph.crude
#check Bases.Draws.SplitGraph.ratio
#check Bases.Draws.single_cost
#check Bases.Draws.visit_lower
#check Bases.Draws.double_insert
#check Bases.Draws.double_avg
#check Bases.Draws.double_cost
#check Bases.Draws.prior_ratio
#check Bases.Draws.third_cost
#check Bases.Draws.refined_cap
#check Bases.Profile.cost_estimate
#check Bases.Profile.insert_test
#check Bases.Profile.coin_local
#check Bases.Profile.forecast_nn
#check Bases.Profile.forecast_step
#check Bases.Profile.forecast_minor
#check Bases.Profile.hybrid
#check Bases.Profile.tariff_total
#check Bases.sum_at_zero
#check Bases.binary_profile
#check Bases.binary_curve
#check Bases.missed_zero
#check Bases.omitted_error
#check Bases.binary_log
#check Bases.binary_rise
#check Bases.binary_bound
#check Bases.fq_card
#check Bases.fq_order
#check Bases.fq_grow
#check Bases.binary_good
#check Bases.binary_even
#check Bases.binary_mean_limit
#check Bases.binary_size
#check Bases.binary_cover
#check Bases.centralizer_separation
#check Bases.Regime.joint_envelope
#check Bases.covariance_transfer
#check Bases.Regime.covariance_small
#check Bases.outer_charge
#check Bases.binary_lower
#check Bases.peak_scale
#check Bases.peak_regime
#check Bases.peak_bulk
#check Bases.peak_intensity
#check Bases.coin_optimal
#check Bases.Profile.penalty_step
#check Bases.Profile.compare_step
#check Bases.Profile.iterate
#check Bases.Profile.read_pool
#check Bases.Profile.diagonal_stable
#check Bases.Profile.second_nn
#check Bases.Profile.budget_sq
#check Bases.Profile.coin_profiles
#check Bases.odd_roots
#check Bases.pair_order
#check Bases.factor_rate
#check Bases.factor_rt
#check Bases.factor_sum
#check Bases.product_profile
#check Bases.Cycle.size
#check Bases.cyclic_profile
#check Bases.ProductProfile.log_size
#check Bases.ProductProfile.uncorrected_value
#check Bases.ProductProfile.pay
#check Bases.ProductProfile.corrected_value
#check Bases.ideal_log
#check Bases.ideal_gap
#check Bases.pay_shift
#check Bases.gap_continuity
#check Bases.Spot.field_log
#check Bases.Spot.field_scale
#check Bases.Spot.identity_cost
#check Bases.Spot.ordinary_total
#check Bases.Spot.bounded
#check Bases.Spot.ordinary_light
#check Bases.Spot.ordinary_void
#check Bases.Spot.resolve
#check Bases.Spot.mean_form
#check Bases.Spot.mean_edge
#check Bases.Spot.critical_fail
#check Bases.Spot.class_one
#check Bases.Spot.common_scale
#check Bases.Spot.orbit_pair
#check Bases.Spot.class_two
#check Bases.Spot.at_one
#check Bases.Spot.at_two
#check Bases.excessPair_complement
#check Bases.excessPair_mono
#check Bases.excessPair_marginal
#check Bases.prior_length
#check Bases.scaled_width
#check Bases.stretchBy_ratio
#check Bases.pair_asymptotic
#check Bases.uniform_shape
#check Bases.CoreLabels.compare
#check Bases.peak_optimal
#check Bases.bench_regime
#check Bases.bench_optimal
#check Bases.share_domain
#check Bases.common_product
#check Bases.common_exact
#check Bases.class_fraction
#check Bases.class_guard
#check Bases.Regime.peak_given
#check Bases.Regime.arcsine_ceiling
#check Bases.Regime.critical_ceiling
#check Bases.Profile.weak_set
#check Bases.Profile.weak_sum
#check Bases.Profile.square_average
#check Bases.Profile.count_sq
#check Bases.Profile.square_anti
#check Bases.Profile.masked
#check Bases.Profile.no_exposure
#check Bases.Profile.alone_value
#check Bases.Profile.first_free
#check Bases.Profile.bound_by_union
#check Bases.Profile.first_mean
#check Bases.Profile.second_mean
#check Bases.Profile.switch_scale
#check Bases.Profile.switch_room
#check Bases.Profile.switch_hess
#check Bases.Action.zero
#check Bases.Motion.unit
#check Bases.Motion.product
#check Bases.Motion.flip
#check Bases.Motion.card
#check Bases.Motion.order
#check Bases.Motion.commute
#check Bases.prime_power_ok
#check Bases.large_field
#check Bases.char_odd
#check Bases.not_square
#check Bases.minus_one_ne
#check Bases.multiplier_square
#check Bases.signs_oppose
#check Bases.squares_filter
#check Bases.squares_size
#check Bases.squares_odd
#check Bases.signs_count
#check Bases.central_inj
#check Bases.affine_order
#check Bases.affine_odd
#check Bases.affine_eq
#check Bases.affine_bound
#check Bases.orbit_unity
#check Bases.affine_iso
#check Bases.orbit_spend
#check Bases.row_deterministic
#check Bases.cl_nontrivial
#check Bases.peer_witness
#check Bases.Regime.polarized_rows
#check Bases.Regime.polarized_TV
#check Bases.covariance_lower_TV
#check Bases.reference_bits
#check Bases.fraction_lower
#check Bases.heavy_barrier
#check Bases.Regime.must_polarize
#check Bases.Regime.independent_iff
#check Bases.size_odd
#check Bases.base_grow
#check Bases.W_grow
#check Bases.fine_grow
#check Bases.model_inv
#check Bases.model_grow
#check Bases.tall_size
#check Bases.Tall.dpos
#check Bases.Tall.accurate
#check Bases.Tall.d_grow
#check Bases.Tall.inverse
#check Bases.Tall.asymptotic_size
#check Bases.Tall.small_log
#check Bases.Tall.d_tiny
#check Bases.Tall.q_tiny
#check Bases.Tall.small
#check Bases.Tall.size_ratio
#check Bases.Tall.y_ratio
#check Bases.Tall.b_ratio
#check Bases.rootless
#check Bases.cube_free
#check Bases.cube_core
#check Bases.uniform_deviation
#check Bases.uniform_optimal
#check Bases.mixed_bound
#check Bases.pair_review
#check Bases.cov_clear
#check Bases.pair_split
#check Bases.pair_lower
#check Bases.pair_upper
#check Bases.pair_separate
#check Bases.central_complement
#check Bases.pair_clear_term
#check Bases.pair_distance
#check Bases.count_probe
#check Bases.count_probe_at
#check Bases.lap_test
#check Bases.lap_poisson
#check Bases.lap_lower
#check Bases.mean_bound
#check Bases.Factor.extract
#check Bases.Factor.extract_coefficients
#check Bases.Factor.factor_pass
#check Bases.Factor.obstruction
#check Bases.Regime.heavy_count_impossible
#check Bases.Regime.must_light
#check Bases.Regime.poisson_iff
#check Bases.normal_inverse
#check Bases.normal_parameter
#check Bases.critical_floor
#check Bases.Regime.mu_grow
#check Bases.share_stretch
#check Bases.common_reserve
#check Bases.share_limit
#check Bases.orbit_locked
#check Bases.critical_pairs
#check Bases.Tall.root_payment
#check Bases.Tall.pay_rapid
#check Bases.Tall.bulk_rapid
#check Bases.Tall.log_change
#check Bases.Tall.L_eq
#check Bases.Tall.full_ratio
#check Bases.Tall.log_order
#check Bases.Tall.full_grow
#check Bases.Tall.domain
#check Bases.Tall.y_value
#check Bases.Tall.b_value
#check Bases.Tall.y_center
#check Bases.Tall.b_center
#check Bases.Tall.matching_base
#check Bases.Tall.matching
#check Bases.Tall.matched_secondary
#check Bases.Tall.matched_leading
#check Bases.sharp_size
#check Bases.sharp_formula
#check Bases.exact_sharpness
#check Bases.parity_sign
#check Bases.parity_neg
#check Bases.parity_one
#check Bases.Signed.mul_first
#check Bases.Signed.mul_vector
#check Bases.Signed.mul_z
#check Bases.Signed.ext
#check Bases.Signed.at_zero
#check Bases.Signed.at_inj
#check Bases.Signed.vector_size
#check Bases.Signed.base_size
#check Bases.Signed.order
#check Bases.Signed.move_iff
#check Bases.Signed.exceptional_pair
#check Bases.Signed.exceptional_length
#check Bases.Signed.residual_not_pure
#check Bases.Signed.double_nonzero
#check Bases.Signed.classify
#check Bases.Signed.nonzero_root
#check Bases.Signed.minus_count
#check Bases.Signed.unity_roots
#check Bases.Signed.id_count
#check Bases.Signed.mark_count
#check Bases.Signed.commuting
#check Bases.Signed.translation_bound
#check Bases.Signed.scalar_bound
#check Bases.Signed.signed_bound
#check Bases.Signed.signed_iso
#check Bases.Profile.profile_fixed
#check Bases.Profile.draw_loss
#check Bases.Profile.late
#check Bases.Profile.shift_cost
#check Bases.Profile.profile_words
#check Bases.Spot.limiting_intensity
#check Bases.Spot.independent_gap
#check Bases.Spot.singleton_independence
#check Bases.Spot.count_obstruction
#check Bases.Spot.single_count_gap
#check Bases.Spot.exact_distance
#check Bases.Profile.Window.half
#check Bases.Profile.Window.hp
#check Bases.Profile.Window.positive
#check Bases.Profile.Window.basic
#check Bases.Profile.Window.second_bound
#check Bases.Profile.Window.coin_bound
#check Bases.Profile.Window.size_cost
#check Bases.Profile.Window.simultaneous
#check Bases.affine_witness
#check Bases.signed_witness
#check Bases.Spot.survival_window
#check Bases.Witness.critical
#check Bases.Witness.super
#check Bases.Witness.transitions
#check Bases.explicit_transitions
#check Bases.Draws.mean_first
#check Bases.Draws.mean_penalty
#check Bases.Draws.mean_refined
#check Bases.Draws.mean_growth
#check Bases.Draws.final_cap
#check Bases.Draws.exp_neg_quadratic
#check Bases.Draws.exponent_step
#check Bases.Draws.avoid_lower
#check Bases.Draws.word_marginal_gap
#check Bases.Draws.forbid_pair
#check Bases.Draws.local_value
#check Bases.Draws.local_second
#check Bases.Draws.central_coin
#check Bases.Draws.half_graph
#check Bases.Heis.mul_law
#check Bases.Heis.unit_law
#check Bases.Heis.inv_law
#check Bases.Heis.twice
#check Bases.Heis.order
#check Bases.Heis.toggle
#check Bases.Heis.comm
#check Bases.Heis.bit
#check Bases.Heis.coordinate
#check Bases.Heis.partner
#check Bases.Heis.half
#check Bases.Heis.symmetry
#check Bases.Heis.bipartite
#check Bases.Heis.graph
#check Bases.Profile.restrict_error
#check Bases.Profile.trim_real
#check Bases.Profile.trim_ideal
#check Bases.Profile.nested_second
#check Bases.Profile.Window.select
#check Bases.Profile.Window.inspect
#check Bases.Lamp.parity
#check Bases.Lamp.impossible
#check Bases.Lamp.commute
#check Bases.Lamp.central_lamps
#check Bases.Lamp.lamp_size
#check Bases.slice_cent
#check Bases.slice_cl
#check Bases.slice_control
#check Bases.fiber_budget
#check Bases.lit_cl
#check Bases.lit_zero
#check Bases.necklace_size
#check Bases.necklace_large
#check Bases.necklace_log
#check Bases.prior_normal
#check Bases.common_influence
#check Bases.Spot.two_gap
#check Bases.normal_gap
#check Bases.Heis.core
#check Bases.Heis.word_optimal
#check Bases.all_optimal
#check Bases.Profile.on_sample
#check Bases.Profile.on_model
#check Bases.Profile.real_law
#check Bases.Profile.ideal_sum
#check Bases.Profile.ideal_law
#check Bases.Profile.variation_projection
#check Bases.Profile.simultaneous_agreement
#check Bases.raised_edge
#check Bases.necklace_mean
#check Bases.failure_at_height
#check Bases.covariance_at_height
#check Bases.lit_peer
#check Bases.lamp_profile
#check Bases.null_pair
#check Bases.critical_locus
#check Bases.flood_result
#check Bases.pair_locus
#check Bases.Regime.marginal_iff
#check Bases.Regime.peer_table
#check Bases.Profile.bulk
#check Bases.Profile.slope_ok
#check Bases.Profile.prepare
#check Bases.Profile.Prepared.screen
#check Bases.Profile.Prepared.xp
#check Bases.Profile.Prepared.discarded
#check Bases.Profile.Prepared.paired
#check Bases.Profile.pair_bill
#check Bases.Profile.sparse_bound
#check Bases.Profile.sparse_small
#check Bases.Profile.Scarce.chance
#check Bases.Profile.Scarce.saved
#check Bases.Profile.Scarce.excluded
#check Bases.Profile.below_iff
#check Bases.Profile.shrink
#check Bases.Profile.inside_prod
#check Bases.Profile.inside_size
#check Bases.Profile.not_hit
#check Bases.Profile.possible_mono
#check Bases.Profile.force_more
#check Bases.Profile.forced_low
#check Bases.Profile.inert
#check Bases.Profile.active_change
#check Bases.Profile.direction_unit
#check Bases.Profile.trim_empty
#check Bases.Profile.Scarce.displacement
#check Bases.Profile.Scarce.bias
#check Bases.Profile.Stage.within
#check Bases.Profile.Stage.rotate
#check Bases.Profile.cloud_mono
#check Bases.Profile.cloud_congr
#check Bases.Profile.cloud_const
#check Bases.Profile.cloud_mul
#check Bases.Profile.cloud_add
#check Bases.Profile.cloud_sum
#check Bases.Profile.cloud_step
#check Bases.Profile.cloud_force
#check Bases.Profile.reverse_assoc
#check Bases.Profile.cloud_opposed
#check Bases.Profile.Stage.aggregate
#check Bases.Profile.Stage.predict
#check Bases.Profile.smallMean_pos
#check Bases.Profile.shifted_regime
#check Bases.Profile.bias_template
#check Bases.Profile.heis_up
#check Bases.Profile.bill_le
#check Bases.Profile.gain_coin
#check Bases.Profile.gain_fixed
#check Bases.Profile.gain_word
#check Bases.Profile.signed_examples
#check Bases.Profile.Panel.mean
#check Bases.Profile.Panel.thin
#check Bases.Profile.Panel.compare
#check Bases.Profile.Panel.pair
#check Bases.Profile.few_test
#check Bases.Profile.masked_events
#check Bases.Profile.small_counts
#check Bases.Profile.Panel.few
#check Bases.Profile.cross_size
#check Bases.Profile.no_cross
#check Bases.Profile.cross_positive
#check Bases.Profile.forced_candidate
#check Bases.Profile.Panel.restraint_nn
#check Bases.Profile.Panel.cross
#check Bases.Profile.Panel.forced
#check Bases.Profile.Panel.charged
#check Bases.Profile.Panel.contact
#check Bases.Profile.Panel.cost
#check Bases.Profile.Panel.one_step
#check Bases.Profile.Panel.walk
#check Bases.Profile.Panel.sum_rates
#check Bases.Profile.Panel.localized
#check Bases.Profile.high.decay
#check Bases.Profile.cut.tail
#check Bases.Profile.modest_of_previous
#check Bases.Profile.small_budget
#check Bases.Profile.medium_budget
#check Bases.Profile.weight_nn
#check Bases.Profile.choose_panel
#check Bases.Profile.Panel.inflated
#check Bases.Profile.Panel.starts
#check Bases.Profile.Panel.prefix_estimate
#check Bases.Profile.ask_dist
#check Bases.Profile.ask_few
#check Bases.Profile.few_nested
#check Bases.Profile.few_model
#check Bases.Profile.Panel.cut_at
#check Bases.Profile.Panel.coin_censored
#check Bases.Profile.mask_read
#check Bases.Profile.same_watched
#check Bases.Profile.extract
#check Bases.Profile.watch
#check Bases.Profile.Watch.certify
#check Bases.Profile.Watch.idle
#check Bases.Profile.Watch.paired
#check Bases.Profile.price_nn
#check Bases.Profile.price_next
#check Bases.Profile.Watch.expose
#check Bases.Profile.first_abs
#check Bases.Profile.Watch.one_direction
#check Bases.Profile.Watch.direct
#check Bases.Profile.Watch.two_orders
#check Bases.Profile.second_abs
#check Bases.Profile.censored_fixed
#check Bases.Profile.censored_step
#check Bases.Profile.repeat_mean
#check Bases.Profile.delay
#check Bases.Profile.censored_word
#check Bases.Profile.Panel.transfer
#check Bases.Profile.Window.censored
#check Bases.Profile.Prepared.censored
#check Bases.Profile.clear_event
#check Bases.Profile.Prepared.survival_rate
#check Bases.Article.deletion_labels
#check Bases.Article.packing_labels
#check Bases.Article.sampling_formula
#check Bases.Article.cell_formula
#check Bases.Article.reference_formula
#check Bases.Article.uniformity
#check Bases.Article.uniform_regime
#check Bases.Article.uniform_rate
#check Bases.Article.uniform_survival
#check Bases.Article.uniform_tuples
#check Bases.Article.word_identity
#check Bases.Article.scale_identity
#check Bases.Article.yadin
#check Bases.Article.table_formula
#check Bases.Article.inspection_theorem
#check Bases.Article.sharp_survival

#print axioms Bases.flag_yes
#print axioms Bases.flag_no
#print axioms Bases.flag_nn
#print axioms Bases.flag_le
#print axioms Bases.flag_mono
#print axioms Bases.flag_and
#print axioms Bases.flag_not
#print axioms Bases.Law.ext
#print axioms Bases.Law.mono
#print axioms Bases.Law.const
#print axioms Bases.Law.add
#print axioms Bases.Law.mul
#print axioms Bases.Law.sum
#print axioms Bases.Law.sub
#print axioms Bases.Law.mulR
#print axioms Bases.Law.congr
#print axioms Bases.Law.upper
#print axioms Bases.Law.lower
#print axioms Bases.Law.nn
#print axioms Bases.Law.le
#print axioms Bases.Law.abs
#print axioms Bases.Law.bound
#print axioms Bases.Law.swap
#print axioms Bases.Law.point_apply
#print axioms Bases.Law.map_apply
#print axioms Bases.Law.bind_apply
#print axioms Bases.Law.add_const
#print axioms Bases.Law.sub_const
#print axioms Bases.Law.swap'
#print axioms Bases.Law.zero_avg
#print axioms Bases.Law.conv
#print axioms Bases.Law.push_add
#print axioms Bases.Law.push_sum
#print axioms Bases.Law.point_assoc
#print axioms Bases.Law.chain
#print axioms Bases.Law.Associated.anti
#print axioms Bases.Law.Associated.map
#print axioms Bases.Law.Associated.pair
#print axioms Bases.Law.assoc_sum
#print axioms Bases.to_sqrt
#print axioms Bases.eventually_pos
#print axioms Bases.squeeze_abs
#print axioms Bases.tendsto_shift
#print axioms Bases.log_sqrt
#print axioms Bases.scaled_small
#print axioms Bases.scale_ratio
#print axioms Bases.ratio_grows
#print axioms Bases.swap_scale
#print axioms Bases.limited_of_nonneg
#print axioms Bases.limited_const
#print axioms Bases.limited_lim
#print axioms Bases.Limited.weaken
#print axioms Bases.Limited.plus
#print axioms Bases.Limited.times
#print axioms Bases.Limited.down
#print axioms Bases.nadd
#print axioms Bases.nsub
#print axioms Bases.nconst
#print axioms Bases.Limited.mul_null
#print axioms Bases.Limited.null_mul
#print axioms Bases.nbound
#print axioms Bases.nsquare
#print axioms Bases.via_diff
#print axioms Bases.via_abs
#print axioms Bases.log_power_div
#print axioms Bases.log_root_null
#print axioms Bases.div_trial
#print axioms Bases.root_dominates
#print axioms Bases.divided_limit
#print axioms Bases.weights_one
#print axioms Bases.weights_nn
#print axioms Bases.bits_eq
#print axioms Bases.bits_empty
#print axioms Bases.bits_step
#print axioms Bases.bits_force
#print axioms Bases.harris
#print axioms Bases.force
#print axioms Bases.draw_hit
#print axioms Bases.draw_tilt
#print axioms Bases.flag_union
#print axioms Bases.flag_sum
#print axioms Bases.hits_exist
#print axioms Bases.cover_spec
#print axioms Bases.cover_le
#print axioms Bases.cover_mono
#print axioms Bases.cover_insert
#print axioms Bases.packing_spec
#print axioms Bases.packing_le
#print axioms Bases.packing_mono
#print axioms Bases.packing_insert
#print axioms Bases.score_mono
#print axioms Bases.score_insert
#print axioms Bases.score_empty
#print axioms Bases.score_pos
#print axioms Bases.costs_mono
#print axioms Bases.costs_off
#print axioms Bases.costs_on
#print axioms Bases.Switch.short_le
#print axioms Bases.Switch.test_mono
#print axioms Bases.Switch.test_anti
#print axioms Bases.Switch.no_touch
#print axioms Bases.Switch.forced_free
#print axioms Bases.short_missing
#print axioms Bases.joint_map
#print axioms Bases.marg_bit
#print axioms Bases.joint_pair
#print axioms Bases.joint_chance
#print axioms Bases.marg_chance
#print axioms Bases.joint_mono
#print axioms Bases.bit_mono
#print axioms Bases.bit_chance
#print axioms Bases.cov_nn
#print axioms Bases.missing_anti
#print axioms Bases.mem_off
#print axioms Bases.row_nn
#print axioms Bases.total_nn
#print axioms Bases.span_nn
#print axioms Bases.pairs_nn
#print axioms Bases.sum_bits
#print axioms Bases.total_card
#print axioms Bases.pairs_le
#print axioms Bases.Chance.dist
#print axioms Bases.Chance.affine
#print axioms Bases.Test.eval
#print axioms Bases.Test.flag
#print axioms Bases.Test.comp
#print axioms Bases.variation_le
#print axioms Bases.le_variation
#print axioms Bases.TV_le
#print axioms Bases.Test.bound
#print axioms Bases.TV_nn
#print axioms Bases.TV_one
#print axioms Bases.TV_symm
#print axioms Bases.TV_triangle
#print axioms Bases.TV_map
#print axioms Bases.reps_iff
#print axioms Bases.pair_match
#print axioms Bases.reps_pair
#print axioms Bases.reps_sub
#print axioms Bases.pool_shape
#print axioms Bases.incident_mem
#print axioms Bases.pool_degree
#print axioms Bases.mem_central
#print axioms Bases.mem_roots
#print axioms Bases.mem_orbit
#print axioms Bases.mem_conjugators
#print axioms Bases.self_orbit
#print axioms Bases.self_central
#print axioms Bases.central_pos
#print axioms Bases.orbit_pos
#print axioms Bases.roots_le
#print axioms Bases.sum_roots
#print axioms Bases.orbit_symm
#print axioms Bases.orbit_trans
#print axioms Bases.orbit_eq
#print axioms Bases.conjugators_card
#print axioms Bases.orbit_mul
#print axioms Bases.central_const
#print axioms Bases.roots_const
#print axioms Bases.mem_labels
#print axioms Bases.labels_pair
#print axioms Bases.links_pair
#print axioms Bases.links_labels
#print axioms Bases.links_size
#print axioms Bases.links_card_eq
#print axioms Bases.product_conjugate
#print axioms Bases.common_orbit
#print axioms Bases.mass_sum
#print axioms Bases.mass_nn
#print axioms Bases.mass_pos
#print axioms Bases.mass_zero
#print axioms Bases.mass_one
#print axioms Bases.mass_base
#print axioms Bases.mass_step
#print axioms Bases.mass_add
#print axioms Bases.psi_zero
#print axioms Bases.psi_one
#print axioms Bases.psi_step
#print axioms Bases.psi_nn
#print axioms Bases.psi_le
#print axioms Bases.psi_chance
#print axioms Bases.psi_ge
#print axioms Bases.psi_pos
#print axioms Bases.psi_mono
#print axioms Bases.capped_nn
#print axioms Bases.cap_sum
#print axioms Bases.capped_sum
#print axioms Bases.pois_eq
#print axioms Bases.pois_stop
#print axioms Bases.pois_atom
#print axioms Bases.flag_range
#print axioms Bases.pois_low
#print axioms Bases.test_cap
#print axioms Bases.same_cap
#print axioms Bases.pois_short
#print axioms Bases.pois_cap
#print axioms Bases.conv_mass
#print axioms Bases.splitting
#print axioms Bases.pois_0
#print axioms Bases.capped_hasSum
#print axioms Bases.psi_log_lower
#print axioms Bases.psi_add
#print axioms Bases.psi_anti
#print axioms Bases.linear_mass
#print axioms Bases.two_masses
#print axioms Bases.trial_error
#print axioms Bases.Rapid.null
#print axioms Bases.Rapid.small
#print axioms Bases.Rapid.congr
#print axioms Bases.Rapid.add
#print axioms Bases.Rapid.sub
#print axioms Bases.Rapid.left
#print axioms Bases.Rapid.right
#print axioms Bases.Rapid.scale
#print axioms Bases.Rapid.power
#print axioms Bases.Rapid.times
#print axioms Bases.Rapid.abs
#print axioms Bases.Rapid.below
#print axioms Bases.Rapid.down
#print axioms Bases.Rapid.from_square
#print axioms Bases.Rapid.resize
#print axioms Bases.rapid_exp
#print axioms Bases.rapid_log
#print axioms Bases.delta_method
#print axioms Bases.log_delta
#print axioms Bases.Rapid.exp_sub
#print axioms Bases.Rapid.near
#print axioms Bases.Rapid.log
#print axioms Bases.Rapid.sqrt_one
#print axioms Bases.Rapid.inv_one
#print axioms Bases.Rapid.product
#print axioms Bases.Rapid.factor
#print axioms Bases.Rapid.log_scale
#print axioms Bases.Rapid.mul_log
#print axioms Bases.Rapid.flip
#print axioms Bases.Rapid.upper_approx
#print axioms Bases.inv_grow
#print axioms Bases.near_ratio
#print axioms Bases.tally_sum
#print axioms Bases.tally_cov
#print axioms Bases.corr_sign
#print axioms Bases.tally_perturb
#print axioms Bases.incident_error
#print axioms Bases.blend_test
#print axioms Bases.insert_test
#print axioms Bases.peel
#print axioms Bases.peel_compare
#print axioms Bases.drift_nn
#print axioms Bases.drift_sub
#print axioms Bases.discrepancy_nn
#print axioms Bases.compare_light
#print axioms Bases.TV_split
#print axioms Bases.TV_direct
#print axioms Bases.prior_zero
#print axioms Bases.prior_step
#print axioms Bases.mass_diff
#print axioms Bases.psi_diff
#print axioms Bases.psi_continuous
#print axioms Bases.prior_tail
#print axioms Bases.cutoff_flow
#print axioms Bases.Flow.delta
#print axioms Bases.prior_sum
#print axioms Bases.energy_diff
#print axioms Bases.lower_shift
#print axioms Bases.lower_one
#print axioms Bases.lower_two
#print axioms Bases.lower_square
#print axioms Bases.last_shift
#print axioms Bases.psi_variance
#print axioms Bases.psi_square_bound
#print axioms Bases.threshold_square
#print axioms Bases.tail_count_bound
#print axioms Bases.conditional_cancel
#print axioms Bases.mass_tilt
#print axioms Bases.tail_tilt
#print axioms Bases.Factor.exp_mass
#print axioms Bases.Factor.sum_majorant
#print axioms Bases.Factor.product_series
#print axioms Bases.Factor.no_roots
#print axioms Bases.Factor.no_finite_factor
#print axioms Bases.solo_iff
#print axioms Bases.solo_pair
#print axioms Bases.center_pair
#print axioms Bases.center_fiber
#print axioms Bases.private_row
#print axioms Bases.private_sum
#print axioms Bases.mem_peers
#print axioms Bases.peers_card
#print axioms Bases.reps_decompose
#print axioms Bases.sum_reps
#print axioms Bases.shared_sum
#print axioms Bases.multiple_labels
#print axioms Bases.order_pos
#print axioms Bases.order_one
#print axioms Bases.cl_one
#print axioms Bases.cl_pos
#print axioms Bases.cent_pos
#print axioms Bases.rt_nn
#print axioms Bases.rt_cent
#print axioms Bases.sum_rt
#print axioms Bases.cl_cent
#print axioms Bases.rate_order
#print axioms Bases.mu_sum
#print axioms Bases.mu_decomp
#print axioms Bases.mu_orbit
#print axioms Bases.rate_range
#print axioms Bases.common_nn
#print axioms Bases.scale_nn
#print axioms Bases.exclusive_lo
#print axioms Bases.mu_rt
#print axioms Bases.mu_nn
#print axioms Bases.mu_hi
#print axioms Bases.mu_lo
#print axioms Bases.mu_half
#print axioms Bases.common_row
#print axioms Bases.common_ratio
#print axioms Bases.valid_failure
#print axioms Bases.intensity_nn
#print axioms Bases.Switch.to_force
#print axioms Bases.Switch.shift_nn
#print axioms Bases.Switch.shift_error
#print axioms Bases.Switch.switch_exact
#print axioms Bases.Switch.chance_nn
#print axioms Bases.Switch.chance_mono
#print axioms Bases.Switch.edge_lower
#print axioms Bases.Switch.pois_lower
#print axioms Bases.Switch.edge_error
#print axioms Bases.Switch.tag_zero
#print axioms Bases.Switch.local_bound
#print axioms Bases.Close.zero
#print axioms Bases.Close.symm
#print axioms Bases.Close.trans
#print axioms Bases.Close.mono
#print axioms Bases.Close.avg
#print axioms Bases.Close.half
#print axioms Bases.Close.error
#print axioms Bases.square_injective
#print axioms Bases.unsquare_spec
#print axioms Bases.unsquare_sq
#print axioms Bases.unsquare_zero
#print axioms Bases.unsquare_power
#print axioms Bases.unsquare_add
#print axioms Bases.twist_assoc
#print axioms Bases.twist_sq
#print axioms Bases.twist_symm
#print axioms Bases.PairGroup.mul_law
#print axioms Bases.PairGroup.unit_law
#print axioms Bases.PairGroup.inv_law
#print axioms Bases.PairGroup.order
#print axioms Bases.PairGroup.sum_all
#print axioms Bases.PairGroup.square
#print axioms Bases.PairGroup.cent_iff
#print axioms Bases.PairGroup.second_free
#print axioms Bases.PairGroup.centrals
#print axioms Bases.PairGroup.root_count
#print axioms Bases.PairGroup.ratios
#print axioms Bases.PairGroup.same_multiset
#print axioms Bases.Slope.left
#print axioms Bases.Slope.right
#print axioms Bases.Slope.locate
#print axioms Bases.Slope.unique
#print axioms Bases.Slope.error
#print axioms Bases.make_crossing
#print axioms Bases.pick_nn
#print axioms Bases.pick_mono
#print axioms Bases.pick_ok
#print axioms Bases.pick_sq
#print axioms Bases.pick_exact
#print axioms Bases.reselect
#print axioms Bases.curve_formula
#print axioms Bases.theta_slope
#print axioms Bases.curve_slope
#print axioms Bases.curve_le
#print axioms Bases.theta_bounds
#print axioms Bases.logN_range
#print axioms Bases.theta_cross
#print axioms Bases.curve_cross
#print axioms Bases.yc
#print axioms Bases.bc
#print axioms Bases.center_order
#print axioms Bases.y_range
#print axioms Bases.yadin_equation
#print axioms Bases.yadin_identity
#print axioms Bases.threshold_nn
#print axioms Bases.Switch.bill_nn
#print axioms Bases.Switch.replace_one
#print axioms Bases.Switch.replacement
#print axioms Bases.Switch.touch_bound
#print axioms Bases.Switch.near_flip
#print axioms Bases.Switch.charge
#print axioms Bases.stirling_mass
#print axioms Bases.dev_log_bound
#print axioms Bases.dev_remainder
#print axioms Bases.tail_sandwich
#print axioms Bases.mass_psi
#print axioms Bases.point_ratio
#print axioms Bases.tail_power
#print axioms Bases.cost_pos
#print axioms Bases.tiltSlope_pos
#print axioms Bases.barrier_pos
#print axioms Bases.cost_split
#print axioms Bases.cost_scale
#print axioms Bases.cost_lower
#print axioms Bases.psi_mass_limit
#print axioms Bases.logError_formula
#print axioms Bases.precise_tail
#print axioms Bases.odd_binary
#print axioms Bases.no_three
#print axioms Bases.cube_injective
#print axioms Bases.cube_counts
#print axioms Bases.norm_unit
#print axioms Bases.norm_diagonal
#print axioms Bases.norm_vertical
#print axioms Bases.circle_nonzero
#print axioms Bases.circle_count
#print axioms Bases.collision
#print axioms Bases.zero_fibre
#print axioms Bases.cubic_triple
#print axioms Bases.value_sizes
#print axioms Bases.fibre_first
#print axioms Bases.fibre_second
#print axioms Bases.cubic_defect
#print axioms Bases.cap_add
#print axioms Bases.Stable.shift
#print axioms Bases.Stable.short
#print axioms Bases.Agree.symm
#print axioms Bases.Agree.trans
#print axioms Bases.Agree.weaken
#print axioms Bases.Agree.add
#print axioms Bases.Agree.sum
#print axioms Bases.mark_zero
#print axioms Bases.mark_add
#print axioms Bases.mark_sum
#print axioms Bases.Law.fixed
#print axioms Bases.agree_cell
#print axioms Bases.agree_group
#print axioms Bases.agree_omit
#print axioms Bases.bulk_reserve
#print axioms Bases.reserve_one
#print axioms Bases.reserve_two
#print axioms Bases.b_range
#print axioms Bases.tangent_label
#print axioms Bases.pick_term
#print axioms Bases.tangent_sum
#print axioms Bases.saddle_mono
#print axioms Bases.saddle_cross
#print axioms Bases.saddle_grow
#print axioms Bases.limit_exp
#print axioms Bases.square_complete
#print axioms Bases.saddle_charge
#print axioms Bases.sqrt_charge
#print axioms Bases.gap_bound_core
#print axioms Bases.stability_envelope
#print axioms Bases.gap_upper
#print axioms Bases.coupled_blocks
#print axioms Bases.cellMass_single
#print axioms Bases.cellMass_pair
#print axioms Bases.cellMass_other
#print axioms Bases.pool_mono
#print axioms Bases.coupled_local
#print axioms Bases.coupled_single
#print axioms Bases.overlap_symm
#print axioms Bases.overlap_zero
#print axioms Bases.overlap_nn
#print axioms Bases.overlap_le
#print axioms Bases.agree_private
#print axioms Bases.model_partition
#print axioms Bases.coupled_pair
#print axioms Bases.defects_anti
#print axioms Bases.observed_assoc
#print axioms Bases.step_assoc
#print axioms Bases.coupled_assoc
#print axioms Bases.reference_assoc
#print axioms Bases.observed_joint
#print axioms Bases.reference_joint
#print axioms Bases.reference_marg
#print axioms Bases.uniformOn_avg
#print axioms Bases.uniformOn_congr
#print axioms Bases.fair_avg
#print axioms Bases.fair_perm
#print axioms Bases.permute_id
#print axioms Bases.permute_mul
#print axioms Bases.permute_card
#print axioms Bases.permute_le
#print axioms Bases.permute_into
#print axioms Bases.symAvg_perm
#print axioms Bases.symAvg_eq
#print axioms Bases.iid_zero
#print axioms Bases.iid_succ
#print axioms Bases.sym_sum
#print axioms Bases.fixed_avg
#print axioms Bases.fixed_sym
#print axioms Bases.coin_sym
#print axioms Bases.iid_sym
#print axioms Bases.cons_support
#print axioms Bases.iid_words
#print axioms Bases.sharedTail_zero
#print axioms Bases.pairLaw_eval
#print axioms Bases.reference_pair
#print axioms Bases.independent_pair
#print axioms Bases.coupled_peers
#print axioms Bases.energy_convex
#print axioms Bases.shared_convex
#print axioms Bases.convex_origin
#print axioms Bases.covariance_chord
#print axioms Bases.shared_marginal
#print axioms Bases.marked_psi
#print axioms Bases.shared_variance
#print axioms Bases.shared_decay
#print axioms Bases.reference_total
#print axioms Bases.row_peer_sum
#print axioms Bases.row_central
#print axioms Bases.row_chord
#print axioms Bases.row_bound
#print axioms Bases.row_decay
#print axioms Bases.pool_cost
#print axioms Bases.costConst_nn
#print axioms Bases.budget
#print axioms Bases.compare_tuple
#print axioms Bases.compare_loops
#print axioms Bases.high_reference
#print axioms Bases.high_observed
#print axioms Bases.slack_nn
#print axioms Bases.tuple_envelope
#print axioms Bases.Law.cs
#print axioms Bases.Twice.origin
#print axioms Bases.Twice.add
#print axioms Bases.Twice.pair
#print axioms Bases.reference_twice
#print axioms Bases.factorial_bound
#print axioms Bases.active_iff
#print axioms Bases.removed_iff
#print axioms Bases.deletion_min
#print axioms Bases.packing_max
#print axioms Bases.deletion_exact
#print axioms Bases.one_exact
#print axioms Bases.Triangle.contains
#print axioms Bases.Triangle.exact_cost
#print axioms Bases.Triangle.cycle
#print axioms Bases.Triangle.transpositions
#print axioms Bases.restrict_step
#print axioms Bases.heavy_step
#print axioms Bases.heavy_compare
#print axioms Bases.marg_error
#print axioms Bases.total_error
#print axioms Bases.drift_env
#print axioms Bases.pair_error
#print axioms Bases.row_error
#print axioms Bases.loss_nn
#print axioms Bases.transfer_nn
#print axioms Bases.loss_bound
#print axioms Bases.transfer_bound
#print axioms Bases.discrepancy_bound
#print axioms Bases.labelled_bound
#print axioms Bases.bits_joint
#print axioms Bases.bits_marg
#print axioms Bases.bits_row
#print axioms Bases.separate_bound
#print axioms Bases.heavy_bound
#print axioms Bases.span_bound
#print axioms Bases.span_light
#print axioms Bases.span_reference
#print axioms Bases.price_nn
#print axioms Bases.price_ge
#print axioms Bases.loss_price
#print axioms Bases.total_price
#print axioms Bases.transfer_price
#print axioms Bases.penalty_price
#print axioms Bases.survive_chance
#print axioms Bases.survive_change
#print axioms Bases.cov_diag
#print axioms Bases.full_cov
#print axioms Bases.variance_identity
#print axioms Bases.variance_bound
#print axioms Bases.survive_var
#print axioms Bases.sample_var
#print axioms Bases.large_void
#print axioms Bases.reference_void
#print axioms Bases.clear_empty
#print axioms Bases.clear_univ
#print axioms Bases.clear_ok
#print axioms Bases.clear_change
#print axioms Bases.clear_add
#print axioms Bases.clear_union
#print axioms Bases.safe_stable
#print axioms Bases.clear_map
#print axioms Bases.safe_union
#print axioms Bases.reference_clear
#print axioms Bases.pool_disjoint
#print axioms Bases.support_congr
#print axioms Bases.safe_translate
#print axioms Bases.block_independence
#print axioms Bases.classes_cover
#print axioms Bases.classes_unique
#print axioms Bases.class_product
#print axioms Bases.conjugacy_product
#print axioms Bases.symAvg_test
#print axioms Bases.order_symAvg
#print axioms Bases.expected_avg
#print axioms Bases.expected_anti
#print axioms Bases.test_change
#print axioms Bases.order_test
#print axioms Bases.order_sandwich
#print axioms Bases.ordered_survive
#print axioms Bases.draw_below
#print axioms Bases.Below.mono
#print axioms Bases.Below.diff
#print axioms Bases.Below.flip
#print axioms Bases.bracket_point
#print axioms Bases.bracket_bound
#print axioms Bases.size_compare
#print axioms Bases.large_sample
#print axioms Bases.bits_congr
#print axioms Bases.bits_count_step
#print axioms Bases.count_approx
#print axioms Bases.exp_sum
#print axioms Bases.expectation_chance
#print axioms Bases.countTV_nn
#print axioms Bases.poisson_comparison
#print axioms Bases.expectation_void
#print axioms Bases.void_poisson
#print axioms Bases.discrete_sum
#print axioms Bases.variation_event
#print axioms Bases.atom_total
#print axioms Bases.TV_formula
#print axioms Bases.countTV_formula
#print axioms Bases.stable_cut
#print axioms Bases.cut_translate
#print axioms Bases.law_cut
#print axioms Bases.block_law
#print axioms Bases.split_orbit
#print axioms Bases.double_sum
#print axioms Bases.uncapped_fin
#print axioms Bases.uncapped
#print axioms Bases.reference_hasSum
#print axioms Bases.bell_pos
#print axioms Bases.bell_neg
#print axioms Bases.bell_cont
#print axioms Bases.bell_int
#print axioms Bases.bell_one
#print axioms Bases.Phi_range
#print axioms Bases.bell_dom
#print axioms Bases.bell_test
#print axioms Bases.intervalP_iff
#print axioms Bases.spread_tsum
#print axioms Bases.slab_int
#print axioms Bases.slab_avg
#print axioms Bases.slab_nn
#print axioms Bases.spread_integral
#print axioms Bases.unit_test
#print axioms Bases.spread_int
#print axioms Bases.densityP_int
#print axioms Bases.densityP_unit
#print axioms Bases.spread_bounds
#print axioms Bases.spread_eq
#print axioms Bases.bell_squeeze
#print axioms Bases.spread_trap
#print axioms Bases.spread_limit
#print axioms Bases.weighted_rec
#print axioms Bases.weight_base
#print axioms Bases.weight_nn
#print axioms Bases.restrict_range
#print axioms Bases.Truncated.stop
#print axioms Bases.budget_incr
#print axioms Bases.Truncated.empty
#print axioms Bases.Truncated.recursion
#print axioms Bases.geometric_cost
#print axioms Bases.exp_budget
#print axioms Bases.tuple_truncated
#print axioms Bases.Truncated.compare
#print axioms Bases.review_outside
#print axioms Bases.Truncated.full
#print axioms Bases.coin_error
#print axioms Bases.iid_le
#print axioms Bases.repeat_cost
#print axioms Bases.iid_step
#print axioms Bases.draws_total
#print axioms Bases.repeat_tail
#print axioms Bases.draw_total
#print axioms Bases.draw_deviate
#print axioms Bases.sample_sym
#print axioms Bases.sample_bound
#print axioms Bases.Bracket.valid
#print axioms Bases.Bracket.shift
#print axioms Bases.Bracket.pair
#print axioms Bases.Bracket.bill
#print axioms Bases.Bracket.bottom
#print axioms Bases.Bracket.top
#print axioms Bases.Bracket.middle
#print axioms Bases.coin_actual
#print axioms Bases.transfer_size
#print axioms Bases.transfer_survive
#print axioms Bases.mu_mono
#print axioms Bases.intensity_anti
#print axioms Bases.mono_bracket
#print axioms Bases.mu_increment
#print axioms Bases.shift_growth
#print axioms Bases.mean_bracket
#print axioms Bases.count_chance
#print axioms Bases.count_vanish
#print axioms Bases.count_all
#print axioms Bases.count_zero
#print axioms Bases.sum_indicators
#print axioms Bases.card_partition
#print axioms Bases.class_factor
#print axioms Bases.dev_limit
#print axioms Bases.local_normal
#print axioms Bases.index_scale
#print axioms Bases.density_normal
#print axioms Bases.normal_tests
#print axioms Bases.psi_average
#print axioms Bases.normal_lower
#print axioms Bases.Phi_flip
#print axioms Bases.Phi_zero
#print axioms Bases.Phi_deriv
#print axioms Bases.Phi_cont
#print axioms Bases.Phi_strict
#print axioms Bases.Phi_pos
#print axioms Bases.Phi_lt_one
#print axioms Bases.bivar_ok
#print axioms Bases.Play.n_pos
#print axioms Bases.Play.n_one
#print axioms Bases.Play.L_nn
#print axioms Bases.Play.L_exp
#print axioms Bases.Play.u_nn
#print axioms Bases.Play.x_nn
#print axioms Bases.Play.surv_Q
#print axioms Bases.Regime.weaken
#print axioms Bases.Regime.log_grow
#print axioms Bases.Regime.scale_grow
#print axioms Bases.Regime.prob
#print axioms Bases.Regime.allowance
#print axioms Bases.Regime.selection
#print axioms Bases.Regime.small_log
#print axioms Bases.Regime.prob_null
#print axioms Bases.Regime.budget_limit
#print axioms Bases.Regime.d_null
#print axioms Bases.Regime.has_bracket
#print axioms Bases.Regime.risk_limit
#print axioms Bases.Regime.radius_budget
#print axioms Bases.Regime.multiplier
#print axioms Bases.Regime.residue_limit
#print axioms Bases.Regime.residue_one
#print axioms Bases.Regime.residue_zero
#print axioms Bases.turn_congr
#print axioms Bases.turn_card
#print axioms Bases.turn_nn
#print axioms Bases.turn_anti
#print axioms Bases.oneMore_sym
#print axioms Bases.fixed_bound
#print axioms Bases.turn_diff
#print axioms Bases.oneMore_formula
#print axioms Bases.turn_difference
#print axioms Bases.turn_mixed
#print axioms Bases.bend_incr
#print axioms Bases.bend_mono
#print axioms Bases.change_deriv
#print axioms Bases.grid_rem
#print axioms Bases.size_rem
#print axioms Bases.force_one
#print axioms Bases.draw_gradient
#print axioms Bases.draw_center
#print axioms Bases.bend_gradient
#print axioms Bases.draw_taylor
#print axioms Bases.tilted_test
#print axioms Bases.tilt_step
#print axioms Bases.thinner_step
#print axioms Bases.thinner_base
#print axioms Bases.Truncated.first
#print axioms Bases.Truncated.second
#print axioms Bases.Truncated.detect
#print axioms Bases.ray_pos
#print axioms Bases.ray_ok
#print axioms Bases.ray_cost
#print axioms Bases.normalized_ratio
#print axioms Bases.normalized_dev
#print axioms Bases.center_shift
#print axioms Bases.offset_shift
#print axioms Bases.bulk_split
#print axioms Bases.bulk_critical
#print axioms Bases.bulk_super
#print axioms Bases.psi_strict
#print axioms Bases.bulk_root_exists
#print axioms Bases.bulk_strict
#print axioms Bases.bulk_unique
#print axioms Bases.bulk_precision
#print axioms Bases.bulk_window
#print axioms Bases.taper_mono
#print axioms Bases.taper_one
#print axioms Bases.draw_square
#print axioms Bases.draw_taper
#print axioms Bases.weighted_draw
#print axioms Bases.turn_last
#print axioms Bases.turn_down
#print axioms Bases.unit_curvature
#print axioms Bases.turn_absolute
#print axioms Bases.Smooth.large_index
#print axioms Bases.Smooth.small_index
#print axioms Bases.Smooth.curvature
#print axioms Bases.Smooth.fixed_error
#print axioms Bases.Smooth.fixed_step
#print axioms Bases.GaussianFlow.stretchBy_pos
#print axioms Bases.GaussianFlow.stretchBy_sq
#print axioms Bases.GaussianFlow.offset_bound
#print axioms Bases.GaussianFlow.stretchBy_diff
#print axioms Bases.GaussianFlow.density_diff
#print axioms Bases.GaussianFlow.height_cont
#print axioms Bases.GaussianFlow.density_integrable
#print axioms Bases.GaussianFlow.velocity_bound
#print axioms Bases.GaussianFlow.velocity_diff
#print axioms Bases.GaussianFlow.bell_der
#print axioms Bases.GaussianFlow.height_der
#print axioms Bases.GaussianFlow.drift_der
#print axioms Bases.GaussianFlow.gauss_l1
#print axioms Bases.GaussianFlow.withBell
#print axioms Bases.GaussianFlow.withPhi
#print axioms Bases.GaussianFlow.drift_int
#print axioms Bases.GaussianFlow.velocity_eval
#print axioms Bases.zeroHit
#print axioms Bases.adjacent_gain
#print axioms Bases.absent_anti
#print axioms Bases.avoids_union
#print axioms Bases.avoids_one
#print axioms Bases.avoids_pair
#print axioms Bases.disjoint_size
#print axioms Bases.avoids_base
#print axioms Bases.avoids_adjacent
#print axioms Bases.avoids_excess
#print axioms Bases.avoids_lower
#print axioms Bases.dimers_reps
#print axioms Bases.loopfree_mean
#print axioms Bases.loopfree_size
#print axioms Bases.missing_one_label
#print axioms Bases.marginal_bonus
#print axioms Bases.coin_lower
#print axioms Bases.Profile.variation_increment
#print axioms Bases.Profile.empty_remainder
#print axioms Bases.Profile.thinning_empty
#print axioms Bases.Profile.sum_count
#print axioms Bases.Profile.spare_small
#print axioms Bases.Profile.spare_sq
#print axioms Bases.Profile.extra_moment
#print axioms Bases.Profile.remainder_bound
#print axioms Bases.saddle_log
#print axioms Bases.saddle_origin
#print axioms Bases.saddle_ratio
#print axioms Bases.saddle_div
#print axioms Bases.saddle_phi
#print axioms Bases.saddle_expansion
#print axioms Bases.saddle_leading
#print axioms Bases.secondary_negative
#print axioms Bases.lead_ratio
#print axioms Bases.rapid_center
#print axioms Bases.rapid_slack
#print axioms Bases.envelope_rapid
#print axioms Bases.secondary_upper
#print axioms Bases.centering_gap
#print axioms Bases.gap_small
#print axioms Bases.saddle_rigid
#print axioms Bases.prior_mark
#print axioms Bases.prior_increment
#print axioms Bases.prior_nn
#print axioms Bases.tangent_prior
#print axioms Bases.prior_right
#print axioms Bases.heavy_prior
#print axioms Bases.heavy_quadratic
#print axioms Bases.origin_energy
#print axioms Bases.shared_lower
#print axioms Bases.bell_pair
#print axioms Bases.bell_linear
#print axioms Bases.wedge_diff
#print axioms Bases.wedge_int
#print axioms Bases.slope_dom
#print axioms Bases.wedge_deriv
#print axioms Bases.radial_diff
#print axioms Bases.radial_int
#print axioms Bases.radial_bell
#print axioms Bases.radial_value
#print axioms Bases.slope_integral
#print axioms Bases.param_deriv
#print axioms Bases.arc_diff
#print axioms Bases.wedge_zero
#print axioms Bases.arcsine_law
#print axioms Bases.critical_quadrant
#print axioms Bases.Play.order_run
#print axioms Bases.Play.prob_run
#print axioms Bases.Play.rounding
#print axioms Bases.floor_dist
#print axioms Bases.ceil_dist
#print axioms Bases.setup_ratio
#print axioms Bases.Setup.logs
#print axioms Bases.Setup.scale_null
#print axioms Bases.Setup.error
#print axioms Bases.Play.fits_run
#print axioms Bases.Setup.regime
#print axioms Bases.Setup.auto
#print axioms Bases.Regime.near_p
#print axioms Bases.Regime.near_lo
#print axioms Bases.Regime.near_hi
#print axioms Bases.Proximity.small
#print axioms Bases.Proximity.valid
#print axioms Bases.Proximity.null
#print axioms Bases.Proximity.relative_limit
#print axioms Bases.Proximity.envelope
#print axioms Bases.Proximity.budget_gap
#print axioms Bases.Proximity.price_limit
#print axioms Bases.Proximity.intensity_shift
#print axioms Bases.Proximity.stable_Q
#print axioms Bases.Proximity.limited_Q
#print axioms Bases.Proximity.stable_O
#print axioms Bases.Proximity.growing_Q
#print axioms Bases.Proximity.observed_vanish
#print axioms Bases.Proximity.vanishing_reference
#print axioms Bases.Proximity.penalty_limit
#print axioms Bases.GaussianFlow.translated
#print axioms Bases.GaussianFlow.plackett
#print axioms Bases.GaussianFlow.drop_le
#print axioms Bases.GaussianFlow.drop_mono
#print axioms Bases.GaussianFlow.base_value
#print axioms Bases.GaussianFlow.coefficient
#print axioms Bases.GaussianFlow.flow_compare
#print axioms Bases.GaussianFlow.gaussian_ceiling
#print axioms Bases.GaussianFlow.flow_order
#print axioms Bases.GaussianFlow.centered
#print axioms Bases.GaussianFlow.ceiling_nn
#print axioms Bases.safe_flag
#print axioms Bases.safe_adjoin
#print axioms Bases.clear_one
#print axioms Bases.double_test
#print axioms Bases.pass_formula
#print axioms Bases.clear_two
#print axioms Bases.normal_upper
#print axioms Bases.normal_offset
#print axioms Bases.normal_common
#print axioms Bases.bell_diff
#print axioms Bases.bell_first
#print axioms Bases.bell_second
#print axioms Bases.bell_centered
#print axioms Bases.bell_variance
#print axioms Bases.gauss_const
#print axioms Bases.gauss_mul
#print axioms Bases.gauss_poly
#print axioms Bases.normal_pair_first
#print axioms Bases.normal_pair_second
#print axioms Bases.normal_standard
#print axioms Bases.normal_covariance
#print axioms Bases.mix_cdf
#print axioms Bases.normal_pair_cdf
#print axioms Bases.cutoff_floor
#print axioms Bases.below_floor
#print axioms Bases.light_given
#print axioms Bases.light_uniform
#print axioms Bases.critical_ratio
#print axioms Bases.critical_cost
#print axioms Bases.critical_trial
#print axioms Bases.to_setup
#print axioms Bases.phase_critical
#print axioms Bases.phase_super
#print axioms Bases.Phase.mass
#print axioms Bases.Phase.square_scale
#print axioms Bases.integer_critical
#print axioms Bases.integer_super
#print axioms Bases.fair_indicator
#print axioms Bases.repeat_exp
#print axioms Bases.cost_repeats
#print axioms Bases.Smooth.lose
#print axioms Bases.Smooth.repeats_price
#print axioms Bases.Smooth.uniform_iid
#print axioms Bases.Smooth.sample_error
#print axioms Bases.floor_compare
#print axioms Bases.sparse_iid
#print axioms Bases.Profile.Domination.drift
#print axioms Bases.Profile.Domination.far
#print axioms Bases.Profile.Domination.interior
#print axioms Bases.Profile.Domination.fixed_error
#print axioms Bases.mem_neighbors
#print axioms Bases.neighbor_count
#print axioms Bases.exposed_insert
#print axioms Bases.exposed_count
#print axioms Bases.unexposed
#print axioms Bases.missed_inactive
#print axioms Bases.missed_anti
#print axioms Bases.missed_nn
#print axioms Bases.first_cost
#print axioms Bases.mixed_zero
#print axioms Bases.mixed_charge
#print axioms Bases.mixed_as_avg
#print axioms Bases.one_flip
#print axioms Bases.two_flips
#print axioms Bases.Room.chance
#print axioms Bases.Room.size_pos
#print axioms Bases.Room.cap_lower
#print axioms Bases.Room.connection_bound
#print axioms Bases.Room.contacts
#print axioms Bases.smooth_miss
#print axioms Bases.Regime.growth_survival
#print axioms Bases.Regime.growth_reference
#print axioms Bases.Regime.decondition
#print axioms Bases.Regime.bounded_total
#print axioms Bases.Regime.reference_bound
#print axioms Bases.Regime.diffuse
#print axioms Bases.small_nn
#print axioms Bases.Regime.nonneg
#print axioms Bases.Regime.split
#print axioms Bases.Regime.bounded_coin
#print axioms Bases.Regime.labelled
#print axioms Bases.Regime.survival
#print axioms Bases.screen_assoc
#print axioms Bases.screen_marg
#print axioms Bases.screen_cov
#print axioms Bases.screen_clear
#print axioms Bases.screen_total
#print axioms Bases.screen_span
#print axioms Bases.window_void
#print axioms Bases.LightAt.all
#print axioms Bases.Regime.screened
#print axioms Bases.Regime.noncentral
#print axioms Bases.Regime.selected_small
#print axioms Bases.Regime.incident_sum
#print axioms Bases.Regime.square_sum
#print axioms Bases.Regime.window_limit
#print axioms Bases.Regime.separate_TV
#print axioms Bases.Regime.bernoulli_TV
#print axioms Bases.Regime.poisson_TV
#print axioms Bases.Regime.poisson_void
#print axioms Bases.Regime.max_light
#print axioms Bases.universal_defect_law
#print axioms Bases.Regime.void_light
#print axioms Bases.Regime.unit_light
#print axioms Bases.unit_law
#print axioms Bases.void_at
#print axioms Bases.void_identity
#print axioms Bases.free_anti
#print axioms Bases.free_nonneg
#print axioms Bases.forbid_iff
#print axioms Bases.forbid_symm
#print axioms Bases.void_insert
#print axioms Bases.comm_rate
#print axioms Bases.matched_free
#print axioms Bases.oneMore_match
#print axioms Bases.matching_step
#print axioms Bases.bill_step
#print axioms Bases.match_factor
#print axioms Bases.match_upper
#print axioms Bases.bill_saving
#print axioms Bases.gain_small
#print axioms Bases.fixed_marginal_gap
#print axioms Bases.missed_test
#print axioms Bases.many_roots
#print axioms Bases.price_geo
#print axioms Bases.list_budget
#print axioms Bases.list_shift
#print axioms Bases.list_shift_size
#print axioms Bases.sample_tuple
#print axioms Bases.joint_screen
#print axioms Bases.joint_window
#print axioms Bases.reference_lower
#print axioms Bases.aggregate_lower
#print axioms Bases.bulk_log
#print axioms Bases.Regime.test_mass
#print axioms Bases.Regime.forced
#print axioms Bases.stretch_gt
#print axioms Bases.class_mu
#print axioms Bases.Regime.from_limsup
#print axioms Bases.Regime.phase_tail
#print axioms Bases.stretch_one
#print axioms Bases.stretch_two
#print axioms Bases.alpha_one
#print axioms Bases.alpha_two
#print axioms Bases.phase_light
#print axioms Bases.universal_phase
#print axioms Bases.alpha_two_decimal
#print axioms Bases.alpha_one_decimal
#print axioms Bases.sample_truncation
#print axioms Bases.all_error
#print axioms Bases.Regime.inverse_short
#print axioms Bases.Regime.coin_rate
#print axioms Bases.Regime.xp_null
#print axioms Bases.Regime.price_null
#print axioms Bases.Regime.labelled_rate
#print axioms Bases.dimRay_pos
#print axioms Bases.dimRay_ok
#print axioms Bases.dimRay_cost
#print axioms Bases.sample_detector
#print axioms Bases.Regime.on_curve
#print axioms Bases.Regime.below_unit
#print axioms Bases.Regime.above_unit
#print axioms Bases.width_setup
#print axioms Bases.width_size
#print axioms Bases.below_fraction
#print axioms Bases.above_fraction
#print axioms Bases.allDraws_eq
#print axioms Bases.one_set_question
#print axioms Bases.cover_window
#print axioms Bases.Profile.packing_cover
#print axioms Bases.Profile.lower_rule
#print axioms Bases.Profile.full_read
#print axioms Bases.Profile.read_same
#print axioms Bases.Profile.idle
#print axioms Bases.Profile.alone
#print axioms Bases.Profile.cost_nn
#print axioms Bases.Profile.tariff_nn
#print axioms Bases.Profile.charge_pair
#print axioms Bases.Profile.change_point
#print axioms Bases.Draws.mark_comm
#print axioms Bases.Draws.iid_more
#print axioms Bases.Draws.hit_zero
#print axioms Bases.Draws.hit_add
#print axioms Bases.Draws.positive
#print axioms Bases.Draws.mark_nn
#print axioms Bases.Draws.more_nn
#print axioms Bases.Draws.hit_nn
#print axioms Bases.Draws.hit_upper
#print axioms Bases.Draws.hit_lower
#print axioms Bases.Draws.hit_third
#print axioms Bases.Draws.mean_mark
#print axioms Bases.Draws.times
#print axioms Bases.Draws.portion_nn
#print axioms Bases.Draws.portion_formula
#print axioms Bases.Draws.mark_le
#print axioms Bases.Draws.mark_one
#print axioms Bases.Draws.once
#print axioms Bases.Draws.twice
#print axioms Bases.Draws.mark_two
#print axioms Bases.Draws.mark_three
#print axioms Bases.Draws.tiny_pos
#print axioms Bases.Draws.local_nn
#print axioms Bases.Draws.void_nn
#print axioms Bases.Draws.visit_nn
#print axioms Bases.Draws.void_down
#print axioms Bases.Draws.SplitGraph.append
#print axioms Bases.Draws.SplitGraph.recursion
#print axioms Bases.at_flank
#print axioms Bases.divide_flank
#print axioms Bases.normal_pass
#print axioms Bases.small_noise
#print axioms Bases.normal_fail
#print axioms Bases.scaled_roots
#print axioms Bases.pair_limit
#print axioms Bases.critical_upper
#print axioms Bases.small_class_error
#print axioms Bases.Isolated.card_cl
#print axioms Bases.Isolated.missing
#print axioms Bases.Isolated.failure_bound
#print axioms Bases.Isolated.cost_id
#print axioms Bases.subset_lower
#print axioms Bases.Isolated.bulk_lower
#print axioms Bases.Isolated.bulk_upper
#print axioms Bases.Isolated.mean_upper
#print axioms Bases.clear_orbit
#print axioms Bases.Isolated.orbit_error
#print axioms Bases.Draws.visit_cap
#print axioms Bases.Draws.SplitGraph.mean_cap
#print axioms Bases.Draws.SplitGraph.crude
#print axioms Bases.Draws.SplitGraph.ratio
#print axioms Bases.Draws.single_cost
#print axioms Bases.Draws.visit_lower
#print axioms Bases.Draws.double_insert
#print axioms Bases.Draws.double_avg
#print axioms Bases.Draws.double_cost
#print axioms Bases.Draws.prior_ratio
#print axioms Bases.Draws.third_cost
#print axioms Bases.Draws.refined_cap
#print axioms Bases.Profile.cost_estimate
#print axioms Bases.Profile.insert_test
#print axioms Bases.Profile.coin_local
#print axioms Bases.Profile.forecast_nn
#print axioms Bases.Profile.forecast_step
#print axioms Bases.Profile.forecast_minor
#print axioms Bases.Profile.hybrid
#print axioms Bases.Profile.tariff_total
#print axioms Bases.sum_at_zero
#print axioms Bases.binary_profile
#print axioms Bases.binary_curve
#print axioms Bases.missed_zero
#print axioms Bases.omitted_error
#print axioms Bases.binary_log
#print axioms Bases.binary_rise
#print axioms Bases.binary_bound
#print axioms Bases.fq_card
#print axioms Bases.fq_order
#print axioms Bases.fq_grow
#print axioms Bases.binary_good
#print axioms Bases.binary_even
#print axioms Bases.binary_mean_limit
#print axioms Bases.binary_size
#print axioms Bases.binary_cover
#print axioms Bases.centralizer_separation
#print axioms Bases.Regime.joint_envelope
#print axioms Bases.covariance_transfer
#print axioms Bases.Regime.covariance_small
#print axioms Bases.outer_charge
#print axioms Bases.binary_lower
#print axioms Bases.peak_scale
#print axioms Bases.peak_regime
#print axioms Bases.peak_bulk
#print axioms Bases.peak_intensity
#print axioms Bases.coin_optimal
#print axioms Bases.Profile.penalty_step
#print axioms Bases.Profile.compare_step
#print axioms Bases.Profile.iterate
#print axioms Bases.Profile.read_pool
#print axioms Bases.Profile.diagonal_stable
#print axioms Bases.Profile.second_nn
#print axioms Bases.Profile.budget_sq
#print axioms Bases.Profile.coin_profiles
#print axioms Bases.odd_roots
#print axioms Bases.pair_order
#print axioms Bases.factor_rate
#print axioms Bases.factor_rt
#print axioms Bases.factor_sum
#print axioms Bases.product_profile
#print axioms Bases.Cycle.size
#print axioms Bases.cyclic_profile
#print axioms Bases.ProductProfile.log_size
#print axioms Bases.ProductProfile.uncorrected_value
#print axioms Bases.ProductProfile.pay
#print axioms Bases.ProductProfile.corrected_value
#print axioms Bases.ideal_log
#print axioms Bases.ideal_gap
#print axioms Bases.pay_shift
#print axioms Bases.gap_continuity
#print axioms Bases.Spot.field_log
#print axioms Bases.Spot.field_scale
#print axioms Bases.Spot.identity_cost
#print axioms Bases.Spot.ordinary_total
#print axioms Bases.Spot.bounded
#print axioms Bases.Spot.ordinary_light
#print axioms Bases.Spot.ordinary_void
#print axioms Bases.Spot.resolve
#print axioms Bases.Spot.mean_form
#print axioms Bases.Spot.mean_edge
#print axioms Bases.Spot.critical_fail
#print axioms Bases.Spot.class_one
#print axioms Bases.Spot.common_scale
#print axioms Bases.Spot.orbit_pair
#print axioms Bases.Spot.class_two
#print axioms Bases.Spot.at_one
#print axioms Bases.Spot.at_two
#print axioms Bases.excessPair_complement
#print axioms Bases.excessPair_mono
#print axioms Bases.excessPair_marginal
#print axioms Bases.prior_length
#print axioms Bases.scaled_width
#print axioms Bases.stretchBy_ratio
#print axioms Bases.pair_asymptotic
#print axioms Bases.uniform_shape
#print axioms Bases.CoreLabels.compare
#print axioms Bases.peak_optimal
#print axioms Bases.bench_regime
#print axioms Bases.bench_optimal
#print axioms Bases.share_domain
#print axioms Bases.common_product
#print axioms Bases.common_exact
#print axioms Bases.class_fraction
#print axioms Bases.class_guard
#print axioms Bases.Regime.peak_given
#print axioms Bases.Regime.arcsine_ceiling
#print axioms Bases.Regime.critical_ceiling
#print axioms Bases.Profile.weak_set
#print axioms Bases.Profile.weak_sum
#print axioms Bases.Profile.square_average
#print axioms Bases.Profile.count_sq
#print axioms Bases.Profile.square_anti
#print axioms Bases.Profile.masked
#print axioms Bases.Profile.no_exposure
#print axioms Bases.Profile.alone_value
#print axioms Bases.Profile.first_free
#print axioms Bases.Profile.bound_by_union
#print axioms Bases.Profile.first_mean
#print axioms Bases.Profile.second_mean
#print axioms Bases.Profile.switch_scale
#print axioms Bases.Profile.switch_room
#print axioms Bases.Profile.switch_hess
#print axioms Bases.Action.zero
#print axioms Bases.Motion.unit
#print axioms Bases.Motion.product
#print axioms Bases.Motion.flip
#print axioms Bases.Motion.card
#print axioms Bases.Motion.order
#print axioms Bases.Motion.commute
#print axioms Bases.prime_power_ok
#print axioms Bases.large_field
#print axioms Bases.char_odd
#print axioms Bases.not_square
#print axioms Bases.minus_one_ne
#print axioms Bases.multiplier_square
#print axioms Bases.signs_oppose
#print axioms Bases.squares_filter
#print axioms Bases.squares_size
#print axioms Bases.squares_odd
#print axioms Bases.signs_count
#print axioms Bases.central_inj
#print axioms Bases.affine_order
#print axioms Bases.affine_odd
#print axioms Bases.affine_eq
#print axioms Bases.affine_bound
#print axioms Bases.orbit_unity
#print axioms Bases.affine_iso
#print axioms Bases.orbit_spend
#print axioms Bases.row_deterministic
#print axioms Bases.cl_nontrivial
#print axioms Bases.peer_witness
#print axioms Bases.Regime.polarized_rows
#print axioms Bases.Regime.polarized_TV
#print axioms Bases.covariance_lower_TV
#print axioms Bases.reference_bits
#print axioms Bases.fraction_lower
#print axioms Bases.heavy_barrier
#print axioms Bases.Regime.must_polarize
#print axioms Bases.Regime.independent_iff
#print axioms Bases.size_odd
#print axioms Bases.base_grow
#print axioms Bases.W_grow
#print axioms Bases.fine_grow
#print axioms Bases.model_inv
#print axioms Bases.model_grow
#print axioms Bases.tall_size
#print axioms Bases.Tall.dpos
#print axioms Bases.Tall.accurate
#print axioms Bases.Tall.d_grow
#print axioms Bases.Tall.inverse
#print axioms Bases.Tall.asymptotic_size
#print axioms Bases.Tall.small_log
#print axioms Bases.Tall.d_tiny
#print axioms Bases.Tall.q_tiny
#print axioms Bases.Tall.small
#print axioms Bases.Tall.size_ratio
#print axioms Bases.Tall.y_ratio
#print axioms Bases.Tall.b_ratio
#print axioms Bases.rootless
#print axioms Bases.cube_free
#print axioms Bases.cube_core
#print axioms Bases.uniform_deviation
#print axioms Bases.uniform_optimal
#print axioms Bases.mixed_bound
#print axioms Bases.pair_review
#print axioms Bases.cov_clear
#print axioms Bases.pair_split
#print axioms Bases.pair_lower
#print axioms Bases.pair_upper
#print axioms Bases.pair_separate
#print axioms Bases.central_complement
#print axioms Bases.pair_clear_term
#print axioms Bases.pair_distance
#print axioms Bases.count_probe
#print axioms Bases.count_probe_at
#print axioms Bases.lap_test
#print axioms Bases.lap_poisson
#print axioms Bases.lap_lower
#print axioms Bases.mean_bound
#print axioms Bases.Factor.extract
#print axioms Bases.Factor.extract_coefficients
#print axioms Bases.Factor.factor_pass
#print axioms Bases.Factor.obstruction
#print axioms Bases.Regime.heavy_count_impossible
#print axioms Bases.Regime.must_light
#print axioms Bases.Regime.poisson_iff
#print axioms Bases.normal_inverse
#print axioms Bases.normal_parameter
#print axioms Bases.critical_floor
#print axioms Bases.Regime.mu_grow
#print axioms Bases.share_stretch
#print axioms Bases.common_reserve
#print axioms Bases.share_limit
#print axioms Bases.orbit_locked
#print axioms Bases.critical_pairs
#print axioms Bases.Tall.root_payment
#print axioms Bases.Tall.pay_rapid
#print axioms Bases.Tall.bulk_rapid
#print axioms Bases.Tall.log_change
#print axioms Bases.Tall.L_eq
#print axioms Bases.Tall.full_ratio
#print axioms Bases.Tall.log_order
#print axioms Bases.Tall.full_grow
#print axioms Bases.Tall.domain
#print axioms Bases.Tall.y_value
#print axioms Bases.Tall.b_value
#print axioms Bases.Tall.y_center
#print axioms Bases.Tall.b_center
#print axioms Bases.Tall.matching_base
#print axioms Bases.Tall.matching
#print axioms Bases.Tall.matched_secondary
#print axioms Bases.Tall.matched_leading
#print axioms Bases.sharp_size
#print axioms Bases.sharp_formula
#print axioms Bases.exact_sharpness
#print axioms Bases.parity_sign
#print axioms Bases.parity_neg
#print axioms Bases.parity_one
#print axioms Bases.Signed.mul_first
#print axioms Bases.Signed.mul_vector
#print axioms Bases.Signed.mul_z
#print axioms Bases.Signed.ext
#print axioms Bases.Signed.at_zero
#print axioms Bases.Signed.at_inj
#print axioms Bases.Signed.vector_size
#print axioms Bases.Signed.base_size
#print axioms Bases.Signed.order
#print axioms Bases.Signed.move_iff
#print axioms Bases.Signed.exceptional_pair
#print axioms Bases.Signed.exceptional_length
#print axioms Bases.Signed.residual_not_pure
#print axioms Bases.Signed.double_nonzero
#print axioms Bases.Signed.classify
#print axioms Bases.Signed.nonzero_root
#print axioms Bases.Signed.minus_count
#print axioms Bases.Signed.unity_roots
#print axioms Bases.Signed.id_count
#print axioms Bases.Signed.mark_count
#print axioms Bases.Signed.commuting
#print axioms Bases.Signed.translation_bound
#print axioms Bases.Signed.scalar_bound
#print axioms Bases.Signed.signed_bound
#print axioms Bases.Signed.signed_iso
#print axioms Bases.Profile.profile_fixed
#print axioms Bases.Profile.draw_loss
#print axioms Bases.Profile.late
#print axioms Bases.Profile.shift_cost
#print axioms Bases.Profile.profile_words
#print axioms Bases.Spot.limiting_intensity
#print axioms Bases.Spot.independent_gap
#print axioms Bases.Spot.singleton_independence
#print axioms Bases.Spot.count_obstruction
#print axioms Bases.Spot.single_count_gap
#print axioms Bases.Spot.exact_distance
#print axioms Bases.Profile.Window.half
#print axioms Bases.Profile.Window.hp
#print axioms Bases.Profile.Window.positive
#print axioms Bases.Profile.Window.basic
#print axioms Bases.Profile.Window.second_bound
#print axioms Bases.Profile.Window.coin_bound
#print axioms Bases.Profile.Window.size_cost
#print axioms Bases.Profile.Window.simultaneous
#print axioms Bases.affine_witness
#print axioms Bases.signed_witness
#print axioms Bases.Spot.survival_window
#print axioms Bases.Witness.critical
#print axioms Bases.Witness.super
#print axioms Bases.Witness.transitions
#print axioms Bases.explicit_transitions
#print axioms Bases.Draws.mean_first
#print axioms Bases.Draws.mean_penalty
#print axioms Bases.Draws.mean_refined
#print axioms Bases.Draws.mean_growth
#print axioms Bases.Draws.final_cap
#print axioms Bases.Draws.exp_neg_quadratic
#print axioms Bases.Draws.exponent_step
#print axioms Bases.Draws.avoid_lower
#print axioms Bases.Draws.word_marginal_gap
#print axioms Bases.Draws.forbid_pair
#print axioms Bases.Draws.local_value
#print axioms Bases.Draws.local_second
#print axioms Bases.Draws.central_coin
#print axioms Bases.Draws.half_graph
#print axioms Bases.Heis.mul_law
#print axioms Bases.Heis.unit_law
#print axioms Bases.Heis.inv_law
#print axioms Bases.Heis.twice
#print axioms Bases.Heis.order
#print axioms Bases.Heis.toggle
#print axioms Bases.Heis.comm
#print axioms Bases.Heis.bit
#print axioms Bases.Heis.coordinate
#print axioms Bases.Heis.partner
#print axioms Bases.Heis.half
#print axioms Bases.Heis.symmetry
#print axioms Bases.Heis.bipartite
#print axioms Bases.Heis.graph
#print axioms Bases.Profile.restrict_error
#print axioms Bases.Profile.trim_real
#print axioms Bases.Profile.trim_ideal
#print axioms Bases.Profile.nested_second
#print axioms Bases.Profile.Window.select
#print axioms Bases.Profile.Window.inspect
#print axioms Bases.Lamp.parity
#print axioms Bases.Lamp.impossible
#print axioms Bases.Lamp.commute
#print axioms Bases.Lamp.central_lamps
#print axioms Bases.Lamp.lamp_size
#print axioms Bases.slice_cent
#print axioms Bases.slice_cl
#print axioms Bases.slice_control
#print axioms Bases.fiber_budget
#print axioms Bases.lit_cl
#print axioms Bases.lit_zero
#print axioms Bases.necklace_size
#print axioms Bases.necklace_large
#print axioms Bases.necklace_log
#print axioms Bases.prior_normal
#print axioms Bases.common_influence
#print axioms Bases.Spot.two_gap
#print axioms Bases.normal_gap
#print axioms Bases.Heis.core
#print axioms Bases.Heis.word_optimal
#print axioms Bases.all_optimal
#print axioms Bases.Profile.on_sample
#print axioms Bases.Profile.on_model
#print axioms Bases.Profile.real_law
#print axioms Bases.Profile.ideal_sum
#print axioms Bases.Profile.ideal_law
#print axioms Bases.Profile.variation_projection
#print axioms Bases.Profile.simultaneous_agreement
#print axioms Bases.raised_edge
#print axioms Bases.necklace_mean
#print axioms Bases.failure_at_height
#print axioms Bases.covariance_at_height
#print axioms Bases.lit_peer
#print axioms Bases.lamp_profile
#print axioms Bases.null_pair
#print axioms Bases.critical_locus
#print axioms Bases.flood_result
#print axioms Bases.pair_locus
#print axioms Bases.Regime.marginal_iff
#print axioms Bases.Regime.peer_table
#print axioms Bases.Profile.bulk
#print axioms Bases.Profile.slope_ok
#print axioms Bases.Profile.prepare
#print axioms Bases.Profile.Prepared.screen
#print axioms Bases.Profile.Prepared.xp
#print axioms Bases.Profile.Prepared.discarded
#print axioms Bases.Profile.Prepared.paired
#print axioms Bases.Profile.pair_bill
#print axioms Bases.Profile.sparse_bound
#print axioms Bases.Profile.sparse_small
#print axioms Bases.Profile.Scarce.chance
#print axioms Bases.Profile.Scarce.saved
#print axioms Bases.Profile.Scarce.excluded
#print axioms Bases.Profile.below_iff
#print axioms Bases.Profile.shrink
#print axioms Bases.Profile.inside_prod
#print axioms Bases.Profile.inside_size
#print axioms Bases.Profile.not_hit
#print axioms Bases.Profile.possible_mono
#print axioms Bases.Profile.force_more
#print axioms Bases.Profile.forced_low
#print axioms Bases.Profile.inert
#print axioms Bases.Profile.active_change
#print axioms Bases.Profile.direction_unit
#print axioms Bases.Profile.trim_empty
#print axioms Bases.Profile.Scarce.displacement
#print axioms Bases.Profile.Scarce.bias
#print axioms Bases.Profile.Stage.within
#print axioms Bases.Profile.Stage.rotate
#print axioms Bases.Profile.cloud_mono
#print axioms Bases.Profile.cloud_congr
#print axioms Bases.Profile.cloud_const
#print axioms Bases.Profile.cloud_mul
#print axioms Bases.Profile.cloud_add
#print axioms Bases.Profile.cloud_sum
#print axioms Bases.Profile.cloud_step
#print axioms Bases.Profile.cloud_force
#print axioms Bases.Profile.reverse_assoc
#print axioms Bases.Profile.cloud_opposed
#print axioms Bases.Profile.Stage.aggregate
#print axioms Bases.Profile.Stage.predict
#print axioms Bases.Profile.smallMean_pos
#print axioms Bases.Profile.shifted_regime
#print axioms Bases.Profile.bias_template
#print axioms Bases.Profile.heis_up
#print axioms Bases.Profile.bill_le
#print axioms Bases.Profile.gain_coin
#print axioms Bases.Profile.gain_fixed
#print axioms Bases.Profile.gain_word
#print axioms Bases.Profile.signed_examples
#print axioms Bases.Profile.Panel.mean
#print axioms Bases.Profile.Panel.thin
#print axioms Bases.Profile.Panel.compare
#print axioms Bases.Profile.Panel.pair
#print axioms Bases.Profile.few_test
#print axioms Bases.Profile.masked_events
#print axioms Bases.Profile.small_counts
#print axioms Bases.Profile.Panel.few
#print axioms Bases.Profile.cross_size
#print axioms Bases.Profile.no_cross
#print axioms Bases.Profile.cross_positive
#print axioms Bases.Profile.forced_candidate
#print axioms Bases.Profile.Panel.restraint_nn
#print axioms Bases.Profile.Panel.cross
#print axioms Bases.Profile.Panel.forced
#print axioms Bases.Profile.Panel.charged
#print axioms Bases.Profile.Panel.contact
#print axioms Bases.Profile.Panel.cost
#print axioms Bases.Profile.Panel.one_step
#print axioms Bases.Profile.Panel.walk
#print axioms Bases.Profile.Panel.sum_rates
#print axioms Bases.Profile.Panel.localized
#print axioms Bases.Profile.high.decay
#print axioms Bases.Profile.cut.tail
#print axioms Bases.Profile.modest_of_previous
#print axioms Bases.Profile.small_budget
#print axioms Bases.Profile.medium_budget
#print axioms Bases.Profile.weight_nn
#print axioms Bases.Profile.choose_panel
#print axioms Bases.Profile.Panel.inflated
#print axioms Bases.Profile.Panel.starts
#print axioms Bases.Profile.Panel.prefix_estimate
#print axioms Bases.Profile.ask_dist
#print axioms Bases.Profile.ask_few
#print axioms Bases.Profile.few_nested
#print axioms Bases.Profile.few_model
#print axioms Bases.Profile.Panel.cut_at
#print axioms Bases.Profile.Panel.coin_censored
#print axioms Bases.Profile.mask_read
#print axioms Bases.Profile.same_watched
#print axioms Bases.Profile.extract
#print axioms Bases.Profile.watch
#print axioms Bases.Profile.Watch.certify
#print axioms Bases.Profile.Watch.idle
#print axioms Bases.Profile.Watch.paired
#print axioms Bases.Profile.price_nn
#print axioms Bases.Profile.price_next
#print axioms Bases.Profile.Watch.expose
#print axioms Bases.Profile.first_abs
#print axioms Bases.Profile.Watch.one_direction
#print axioms Bases.Profile.Watch.direct
#print axioms Bases.Profile.Watch.two_orders
#print axioms Bases.Profile.second_abs
#print axioms Bases.Profile.censored_fixed
#print axioms Bases.Profile.censored_step
#print axioms Bases.Profile.repeat_mean
#print axioms Bases.Profile.delay
#print axioms Bases.Profile.censored_word
#print axioms Bases.Profile.Panel.transfer
#print axioms Bases.Profile.Window.censored
#print axioms Bases.Profile.Prepared.censored
#print axioms Bases.Profile.clear_event
#print axioms Bases.Profile.Prepared.survival_rate
#print axioms Bases.Article.deletion_labels
#print axioms Bases.Article.packing_labels
#print axioms Bases.Article.sampling_formula
#print axioms Bases.Article.cell_formula
#print axioms Bases.Article.reference_formula
#print axioms Bases.Article.uniformity
#print axioms Bases.Article.uniform_regime
#print axioms Bases.Article.uniform_rate
#print axioms Bases.Article.uniform_survival
#print axioms Bases.Article.uniform_tuples
#print axioms Bases.Article.word_identity
#print axioms Bases.Article.scale_identity
#print axioms Bases.Article.yadin
#print axioms Bases.Article.table_formula
#print axioms Bases.Article.inspection_theorem
#print axioms Bases.Article.sharp_survival
