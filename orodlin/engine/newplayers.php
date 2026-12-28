<?php
// newplayers.php GAME name...   registers accounts the way register.php does (password "test")
$game = $argv[1];
chdir("$game/phpapp");
set_include_path("$game/phpapp:" . get_include_path());
require_once('includes/common.php');
installAutoloader();
require_once('includes/config.php');
foreach (array_slice($argv, 2) as $i => $name) {
    Player::create(ucfirst($name), "$name@x.invalid", 'test', 'pl', "10.0.0.$i", true);
    echo "$name ", $db->GetOne("SELECT id FROM players WHERE email='$name@x.invalid'"), "\n";
}
