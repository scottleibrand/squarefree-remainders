package datenstructur;

import algorithm.BinPacking;
import data.ScheduleGenerator;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import ui.Run;

/** Feed the certificate to upstream's timetable generator, battery model, and checker. */
public final class Replay {
    private static void check(boolean b, String why) {
        if (!b) throw new IllegalArgumentException(why);
    }

    private static DetailedTimetable timetable(int n, boolean table) {
        var lines = ScheduleGenerator.roundtrips_Aachen(n, Run.CRUN.PARAM.maximumDeviation());
        if (table) {
            // Paper Table A.1 variant only. Keep the original duration and headway.
            for (int i : new int[]{4,6}) {
                var x = lines.get(i);
                lines.set(i, new Busline(x.getMybusline(), x.getMyname(),
                    (i == 4 ? 327 : 421)*60, (i == 4 ? 1482 : 1171)*60 + x.getTriplength(),
                    x.getOrigin(), x.getDestination(), x.getFrequency(), x.getHeadway(),
                    x.getTriplength(), x.getPT(), x.getMaxderivation()));
            }
        }
        var th = new TimeHorizon(3600, 5*3600, 26*3600);
        return new DetailedTimetable(new PeriodicTimetable(lines, th));
    }

    private static void checkTransfers(DetailedTimetable original, DetailedTimetable tt) {
        var events = TransferEvent.simpleTransfereventsFromTimetable(original, 0, 15*60);
        if (tt != original) events = TransferEvent.shiftTransfereventsFromshiftedTimetable(tt, events);
        int transfers = 0;
        for (var te : events) {
            for (Trip t : tt.tripsOfBusline(te.getFirstLine())) {
                if (!te.isInOperationalTime(t)) continue;
                var candidates = tt.tripsOfBusline(te.getSecondLine());
                check(candidates.stream().anyMatch(u -> te.satisfy(t,u)), "transfer "+t);
                transfers++;
            }
        }
        System.out.printf("Upstream transfers %d line pairs, %d arrivals%n", events.size(), transfers);
    }

    private static void controls(DetailedTimetable tt, Bustype type) {
        var checker = new BinPacking(tt.getTriplist(),100);
        for (var method : BinPacking.BinAlg.values()) {
            if (!method.name().contains("FIRST_FIT")) continue;
            var run = new EVSP_Binpacking("control", tt);
            run.solve_partitioning_problem(PartitionAlgorithm.CHORDAL_GRAPH_COLORING);
            run.solve_binpacking(method, type);
            boolean ok = checker.test_feasability(run.result_tripsassigmend);
            System.out.printf("%s %d  checker=%s%n", method,run.busses_needed(),ok);
        }
    }

    public static void main(String[] args) throws Exception {
        var cfg = Run.CRUN.PARAM;
        int n = cfg.numberLines();
        boolean table = args[0].startsWith("table");
        check((n == 5 || n == 8) && (!table || n == 8), "unknown instance");
        var original = timetable(n, table);
        var tt = original;
        if (args.length > 2) {
            var starts = new HashMap<Busline,Double>();
            int i = 0;
            var shifts = args[2].split(",");
            check(shifts.length == original.getBusLines().size(),"wrong number of shifts");
            for (var line : original.getBusLines()) {
                int minutes = Integer.parseInt(shifts[i++]);
                check(minutes % 5 == 0 && Math.abs(minutes) <= 10, "paper time grid");
                double shift = minutes*60.;
                if (Math.abs(shift) > line.getMaxderivation()) {
                    check(args[0].endsWith("-paper"), "shift out of range");
                    System.out.printf("Paper-grid only, exceeding Java shift cap for %s%n",line.getMyname());
                }
                starts.put(line,line.getStarttime()+shift);
            }
            tt = original.adjustedStarttimes(starts);
        }
        var type = cfg.UNIQUE_BUSTYPE();
        System.out.printf("%s %d lines, %d trips, %s, range=%ds, recharge=%ds%n",
            args[0],n,tt.getTriplist().size(),type,cfg.batteryCapacity(),cfg.fullChargeSpeed());
        checkTransfers(original,tt);
        controls(tt,type);

        var trips = new HashMap<String,Trip>();
        for (Trip t : tt.getTriplist()) {
            var key = t.getLine().getMyname().replace("_","")+","+
                ((int)t.getDeparture()/60)+","+((int)t.getArrival()/60);
            check(trips.put(key,t) == null, "duplicate timetable row");
        }
        var buses = new TreeMap<Integer,BinPacking.Bin>();
        double maxError = 0;
        var rows = Files.readAllLines(Path.of(args[1]));
        for (String row : rows.subList(1,rows.size())) {
            var fields = row.split(",");
            int id = Integer.parseInt(fields[0]);
            var trip = trips.remove(fields[1]+","+fields[2]+","+fields[3]);
            check(trip != null,"unknown or repeated trip "+row);
            var bus = buses.computeIfAbsent(id, x -> new BinPacking.Bin(x,type));
            check(bus.add_item(trip), "add failed");
            double driveMinutes = (1.-bus.capUsed()/100.)*cfg.batteryCapacity()/60.;
            String[] fraction = fields[4].split("/",-1);
            check(fraction.length == 1 || fraction.length == 2, "state of charge format");
            double printed = Double.parseDouble(fraction[0]) /
                (fraction.length == 2 ? Double.parseDouble(fraction[1]) : 1.);
            maxError = Math.max(maxError, Math.abs(driveMinutes - printed));
            check(maxError < 1.e-7,"printed state of charge "+row);
        }
        check(trips.isEmpty(),"missing trip");
        var checker = new BinPacking(tt.getTriplist(),100);
        check(checker.test_feasability(new ArrayList<>(buses.values())), "certificate rejected");
        System.out.printf(Locale.ROOT,
            "Certificate accepted by BinPacking.test_feasability, %d buses, max charge error %.3g drive-min%n",
            buses.size(),maxError);
    }
}
