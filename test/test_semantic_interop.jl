using Test
using CQL

# Semantic interoperability scenarios (converted from the old root-level
# test_si.jl demo script into real assertions): observation-equation
# propagation, IFC+BRICK building-ontology integration with cross-ontology
# queries and delta views, and a three-way IFC+BRICK+REC integration.

_c(s) = CQLSym(Symbol(s), CQLTerm[])

@testset "Semantic interoperability" begin

@testset "Observation equation propagation" begin
    env = cql"""
    typeside Ty = literal {
        types Str
        constants hello : Str
    }

    schema S = literal : Ty {
        entities A B
        foreign_keys f : A -> B
        attributes
            x : A -> Str
            y : B -> Str
        observation_equations
            forall a:A . y(f(a)) = x(a)
    }

    instance I = literal : S {
        generators a1 : A  b1 : B
        equations
            f(a1) = b1
            x(a1) = hello
    }
    """
    alg = env.I.algebra
    @test length(carrier(alg, :B)) == 1
    for b in carrier(alg, :B)
        @test eval_att(alg, :y, b) == _c(:hello)
    end
end

@testset "IFC + BRICK two-way integration" begin
    env = cql"""
    typeside Ty = literal {
        types Str
        constants
            R240 R260 R200 R440 R460 : Str
            area_18_68 area_17_12 area_18_32 : Str
            AC_R240 AC_R260 AC_R200 AC_R440 AC_R460 : Str
            TUC_R240 TUC_R260 TUC_R200 TUC_R440 TUC_R460 : Str
    }

    schema IFC = literal : Ty {
        entities
            IfcSpace IfcElement IfcSensor IfcPropertySet
        foreign_keys
            elementInSpace : IfcElement -> IfcSpace
            sensorOf : IfcSensor -> IfcElement
            propSetOf : IfcSensor -> IfcPropertySet
        attributes
            spaceName : IfcSpace -> Str
            spaceArea : IfcSpace -> Str
            elementName : IfcElement -> Str
            deviceId : IfcPropertySet -> Str
    }

    schema BRICK = literal : Ty {
        entities
            Location Equipment Point
        foreign_keys
            hasLocation : Equipment -> Location
            hasPoint : Equipment -> Point
        attributes
            locationName : Location -> Str
            equipmentName : Equipment -> Str
            timeseriesId : Point -> Str
    }

    schema Combined = literal : Ty {
        entities
            Location Equipment Point Sensor PropertySet
        foreign_keys
            hasLocation : Equipment -> Location
            hasPoint : Equipment -> Point
            sensorOf : Sensor -> Equipment
            propSetOf : Sensor -> PropertySet
        attributes
            spaceName : Location -> Str
            spaceArea : Location -> Str
            equipmentName : Equipment -> Str
            timeseriesId : Point -> Str
            deviceId : PropertySet -> Str
        observation_equations
            forall s:Sensor . timeseriesId(hasPoint(sensorOf(s))) = deviceId(propSetOf(s))
    }

    mapping BrickToC = literal : BRICK -> Combined {
        entity Location -> Location
            attributes
                locationName -> spaceName
        entity Equipment -> Equipment
            foreign_keys
                hasLocation -> hasLocation
                hasPoint -> hasPoint
            attributes
                equipmentName -> equipmentName
        entity Point -> Point
            attributes
                timeseriesId -> timeseriesId
    }

    instance BuildingData = literal : Combined {
        generators
            loc_r240 loc_r260 loc_r200 loc_r440 loc_r460 : Location
            eq_r240 eq_r260 eq_r200 eq_r440 eq_r460 : Equipment
            pt_r240 pt_r260 pt_r200 pt_r440 pt_r460 : Point
            sens_r240 sens_r260 sens_r200 sens_r440 sens_r460 : Sensor
            ps_r240 ps_r260 ps_r200 ps_r440 ps_r460 : PropertySet
        multi_equations
            spaceName -> {loc_r240 R240, loc_r260 R260, loc_r200 R200, loc_r440 R440, loc_r460 R460}
            spaceArea -> {loc_r240 area_18_68, loc_r260 area_17_12, loc_r200 area_18_32, loc_r440 area_18_68, loc_r460 area_17_12}
            equipmentName -> {eq_r240 AC_R240, eq_r260 AC_R260, eq_r200 AC_R200, eq_r440 AC_R440, eq_r460 AC_R460}
            hasLocation -> {eq_r240 loc_r240, eq_r260 loc_r260, eq_r200 loc_r200, eq_r440 loc_r440, eq_r460 loc_r460}
            hasPoint -> {eq_r240 pt_r240, eq_r260 pt_r260, eq_r200 pt_r200, eq_r440 pt_r440, eq_r460 pt_r460}
            sensorOf -> {sens_r240 eq_r240, sens_r260 eq_r260, sens_r200 eq_r200, sens_r440 eq_r440, sens_r460 eq_r460}
            propSetOf -> {sens_r240 ps_r240, sens_r260 ps_r260, sens_r200 ps_r200, sens_r440 ps_r440, sens_r460 ps_r460}
            deviceId -> {ps_r240 TUC_R240, ps_r260 TUC_R260, ps_r200 TUC_R200, ps_r440 TUC_R440, ps_r460 TUC_R460}
    }

    schema QueryResult = literal : Ty {
        entities Row
        attributes
            room : Row -> Str
            area : Row -> Str
            equipment : Row -> Str
            device : Row -> Str
    }

    query CrossQuery = literal : Combined -> QueryResult {
        entity Row -> {
            from
                e : Equipment
            attributes
                room -> e.hasLocation.spaceName
                area -> e.hasLocation.spaceArea
                equipment -> e.equipmentName
                device -> e.hasPoint.timeseriesId
        }
    }

    instance QueryOutput = eval CrossQuery BuildingData
    instance BrickView = delta BrickToC BuildingData
    """

    alg = env.BuildingData.algebra
    @test length(carrier(alg, :Location)) == 5
    @test length(carrier(alg, :Equipment)) == 5
    @test length(carrier(alg, :Point)) == 5

    # The observation equation propagates device IDs onto the points
    point_ids = Set(eval_att(alg, :timeseriesId, x) for x in carrier(alg, :Point))
    @test point_ids == Set(_c.([:TUC_R240, :TUC_R260, :TUC_R200, :TUC_R440, :TUC_R460]))

    # Cross-ontology query joins IFC- and BRICK-sourced facts per room
    alg_q = env.QueryOutput.algebra
    rows = carrier(alg_q, :Row)
    @test length(rows) == 5
    pairs = Set((eval_att(alg_q, :room, x), eval_att(alg_q, :device, x)) for x in rows)
    @test (_c(:R240), _c(:TUC_R240)) in pairs
    @test (_c(:R460), _c(:TUC_R460)) in pairs

    # Delta along BrickToC projects the combined data onto the BRICK schema
    alg_b = env.BrickView.algebra
    @test length(carrier(alg_b, :Location)) == 5
    loc_names = Set(eval_att(alg_b, :locationName, x) for x in carrier(alg_b, :Location))
    @test loc_names == Set(_c.([:R240, :R260, :R200, :R440, :R460]))
    @test length(carrier(alg_b, :Point)) == 5
    ts_ids = Set(eval_att(alg_b, :timeseriesId, x) for x in carrier(alg_b, :Point))
    @test ts_ids == Set(_c.([:TUC_R240, :TUC_R260, :TUC_R200, :TUC_R440, :TUC_R460]))
end

@testset "Three-way IFC + BRICK + REC integration" begin
    env = cql"""
    typeside Ty = literal {
        types Str
        constants
            R240 R260 R200 R440 R460 : Str
            area_18_68 area_17_12 area_18_32 : Str
            AC_R240 AC_R260 AC_R200 AC_R440 AC_R460 : Str
            TUC_R240 TUC_R260 TUC_R200 TUC_R440 TUC_R460 : Str
            Vacant PersonB PersonC PersonD PersonE : Str
            rent_350 setpt_22 setpt_26 : Str
            kwh_145 kwh_132 kwh_158 kwh_167 kwh_125 : Str
    }

    schema Combined3 = literal : Ty {
        entities
            Location Equipment Point Sensor PropertySet
            Person Lease Meter
        foreign_keys
            hasLocation : Equipment -> Location
            hasPoint : Equipment -> Point
            sensorOf : Sensor -> Equipment
            propSetOf : Sensor -> PropertySet
            leaseOf : Lease -> Location
            leasee : Lease -> Person
            meterAt : Meter -> Location
        attributes
            spaceName : Location -> Str
            spaceArea : Location -> Str
            equipmentName : Equipment -> Str
            timeseriesId : Point -> Str
            setPointValue : Point -> Str
            deviceId : PropertySet -> Str
            personName : Person -> Str
            monthlyRent : Lease -> Str
            energyUsed : Meter -> Str
        observation_equations
            forall s:Sensor . timeseriesId(hasPoint(sensorOf(s))) = deviceId(propSetOf(s))
    }

    instance ThreeWayData = literal : Combined3 {
        generators
            loc_r240 loc_r260 loc_r200 loc_r440 loc_r460 : Location
            eq_r240 eq_r260 eq_r200 eq_r440 eq_r460 : Equipment
            pt_r240 pt_r260 pt_r200 pt_r440 pt_r460 : Point
            sens_r240 sens_r260 sens_r200 sens_r440 sens_r460 : Sensor
            ps_r240 ps_r260 ps_r200 ps_r440 ps_r460 : PropertySet
            p_vacant p_b p_c p_d p_e : Person
            lease_r240 lease_r260 lease_r200 lease_r440 lease_r460 : Lease
            meter_r240 meter_r260 meter_r200 meter_r440 meter_r460 : Meter
        multi_equations
            spaceName -> {loc_r240 R240, loc_r260 R260, loc_r200 R200, loc_r440 R440, loc_r460 R460}
            spaceArea -> {loc_r240 area_18_68, loc_r260 area_17_12, loc_r200 area_18_32, loc_r440 area_18_68, loc_r460 area_17_12}
            equipmentName -> {eq_r240 AC_R240, eq_r260 AC_R260, eq_r200 AC_R200, eq_r440 AC_R440, eq_r460 AC_R460}
            hasLocation -> {eq_r240 loc_r240, eq_r260 loc_r260, eq_r200 loc_r200, eq_r440 loc_r440, eq_r460 loc_r460}
            hasPoint -> {eq_r240 pt_r240, eq_r260 pt_r260, eq_r200 pt_r200, eq_r440 pt_r440, eq_r460 pt_r460}
            sensorOf -> {sens_r240 eq_r240, sens_r260 eq_r260, sens_r200 eq_r200, sens_r440 eq_r440, sens_r460 eq_r460}
            propSetOf -> {sens_r240 ps_r240, sens_r260 ps_r260, sens_r200 ps_r200, sens_r440 ps_r440, sens_r460 ps_r460}
            deviceId -> {ps_r240 TUC_R240, ps_r260 TUC_R260, ps_r200 TUC_R200, ps_r440 TUC_R440, ps_r460 TUC_R460}
            setPointValue -> {pt_r240 setpt_26, pt_r260 setpt_22, pt_r200 setpt_22, pt_r440 setpt_22, pt_r460 setpt_22}
            personName -> {p_vacant Vacant, p_b PersonB, p_c PersonC, p_d PersonD, p_e PersonE}
            leaseOf -> {lease_r240 loc_r240, lease_r260 loc_r260, lease_r200 loc_r200, lease_r440 loc_r440, lease_r460 loc_r460}
            leasee -> {lease_r240 p_vacant, lease_r260 p_b, lease_r200 p_c, lease_r440 p_d, lease_r460 p_e}
            monthlyRent -> {lease_r240 Vacant, lease_r260 rent_350, lease_r200 rent_350, lease_r440 rent_350, lease_r460 rent_350}
            meterAt -> {meter_r240 loc_r240, meter_r260 loc_r260, meter_r200 loc_r200, meter_r440 loc_r440, meter_r460 loc_r460}
            energyUsed -> {meter_r240 kwh_145, meter_r260 kwh_132, meter_r200 kwh_158, meter_r440 kwh_167, meter_r460 kwh_125}
    }

    schema BillingResult = literal : Ty {
        entities Row
        attributes
            tenant : Row -> Str
            room : Row -> Str
            rent : Row -> Str
            setpoint : Row -> Str
            energy : Row -> Str
    }

    query TenantBilling = literal : Combined3 -> BillingResult {
        entity Row -> {
            from
                l : Lease
                m : Meter
                e : Equipment
            where
                l.leaseOf = m.meterAt
                e.hasLocation = l.leaseOf
            attributes
                tenant -> l.leasee.personName
                room -> l.leaseOf.spaceName
                rent -> l.monthlyRent
                setpoint -> e.hasPoint.setPointValue
                energy -> m.energyUsed
        }
    }

    instance BillingOutput = eval TenantBilling ThreeWayData
    """

    alg = env.ThreeWayData.algebra
    for (en, n) in [(:Location, 5), (:Equipment, 5), (:Person, 5), (:Lease, 5), (:Meter, 5)]
        @test length(carrier(alg, en)) == n
    end

    alg_b = env.BillingOutput.algebra
    rows = carrier(alg_b, :Row)
    @test length(rows) == 5

    # The join must pair each tenant with their own room's meter and setpoint
    billing = Set((eval_att(alg_b, :tenant, x), eval_att(alg_b, :room, x),
                   eval_att(alg_b, :rent, x), eval_att(alg_b, :setpoint, x),
                   eval_att(alg_b, :energy, x)) for x in rows)
    @test (_c(:PersonB), _c(:R260), _c(:rent_350), _c(:setpt_22), _c(:kwh_132)) in billing
    @test (_c(:Vacant), _c(:R240), _c(:Vacant), _c(:setpt_26), _c(:kwh_145)) in billing
    @test (_c(:PersonE), _c(:R460), _c(:rent_350), _c(:setpt_22), _c(:kwh_125)) in billing
end

end
