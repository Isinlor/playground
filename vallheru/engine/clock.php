<?php
// Moves the time of a local server: runs the functions that the game's cron script (reset.php) runs.
// usage: php5.6 clock.php GAMEDIR; then one line per event on stdin: main, small or energy.
chdir($argv[1]);
error_reporting(0);
require 'includes/config.php';
require 'includes/resets.php';
while (($line = fgets(STDIN)) !== false) {
    ob_start();
    switch (trim($line)) {
        case 'main': mainreset(); break;       // 10:00
        case 'small': smallreset(true); break; // 14, 16, 18, 20, 22 and 0 o'clock
        default: energyreset();                // every other 20 minutes
    }
    ob_end_clean();
    echo "done\n";
}
